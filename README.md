# Verified Mystique sVOLE ZK Conversions for ML in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-mystique/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-mystique/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Mystique: Efficient Conversions for Zero-Knowledge Proofs with Applications to Machine Learning* by Chenkai Weng, Kang Yang, Xiang Xie, Jonathan Katz, and Xiao Wang (30th USENIX Security Symposium — USENIX Security 2021, pp. 501–518), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Mystique** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero-Communication Linear IT-MAC Homomorphism (`SVOLEHomomorphicITMAC.lean`)**: Proves that `M[x] = K[x] + Δ · x` closes under addition, scalar multiplication, and public-offset shifts (`(M, K - Δ · c)` authenticates `x + c`), making entire public-weight linear layers **communication-free**!
- **Weighted Bit-Decomposition Equivalence (`BitDecompB2AConversion.lean`)**: Proves `∑_{i < k} 2^i (K_i + Δ · b_i) = (∑_{i < k} 2^i K_i) + Δ · (∑_{i < k} 2^i b_i)` linking boolean ReLU comparison bits directly to arithmetic tensor values!
- **Unique Quotient-Remainder Truncation Check (`FixedPointTruncationProof.lean`)**: Proves over `ℤ` that `x = D * q + r` with `0 ≤ r < D` uniquely determines `q = x / D` (`q_1 = q_2 ∧ r_1 = r_2`)!
- **Unbounded-Remainder Truncation Forgery & IT-MAC Binding (`MystiqueSoundnessExtractor.lean`)**: Proves that omitting `0 ≤ rem < 2^d` allows `x = 2^d (q - 1) + (rem + 2^d)` (`q - 1 ≠ q`!), and that forging `x' ≠ x` with a valid MAC uniquely exposes secret verifier key `Δ = (M' - M) / (x' - x)`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Mystique's Subfield-VOLE (`sVOLE`) IT-MAC invariant `M = K + Δ · x`: free local linear combinations `(M_1 + c · M_2) = (K_1 + c · K_2) + Δ · (x_1 + c · x_2)` with ZERO prover-verifier traffic! | `itmac_additive_homomorphism`, `itmac_public_scalar_homomorphism`, `itmac_public_constant_shift`, `finset_mul_sum`, `itmac_finset_public_weight_dot_product`, `authenticated_zero_check` | [`SVOLEHomomorphicITMAC.lean`](VerifiedMystique/SVOLEHomomorphicITMAC.lean) |
| Mystique's `B2A` / `A2B` bit-decomposition check: authenticated bits `b_i ∈ {0, 1}` lifted into `𝔽_p` via `M_arith = ∑_{i < k} 2^i · M_i` authenticate exact `∑_{i < k} 2^i · b_i` | `b2a_power_of_two_mac_combination`, `binary_expansion_upper_bound`, `sixty_bit_tensor_never_wraps_mersenne61_prime`, `boolean_bit_auth_constraint`, `xor_in_arithmetic_field` | [`BitDecompB2AConversion.lean`](VerifiedMystique/BitDecompB2AConversion.lean) |
| ZK fixed-point truncation witness `x = 2^d · q + rem` (`0 ≤ rem < 2^d`) proving `q = ⌊x / 2^d⌋` via `d`-bit range decomposition of `rem` instead of full bit-division circuits! | `euclid_quotient_remainder_uniqueness`, `valid_witness_equals_exact_floor_quotient`, `truncation_range_bits_strictly_fewer_than_full_width`, `itmac_check_verifies_linear_truncation_relation`, `zero_remainder_exact_multiple` | [`FixedPointTruncationProof.lean`](VerifiedMystique/FixedPointTruncationProof.lean) |
| Unchecked-remainder overflow forgery (`rem ≥ 2^d` lets a cheating prover claim `q' = q - 1` by setting `rem' = rem + 2^d`!) and `Δ`-guessing binding soundness | `omitting_remainder_upper_bound_allows_arbitrary_quotient_shift`, `itmac_forgery_uniquely_exposes_secret_verifier_key_delta`, `oversized_62_bit_b2a_wraps_mersenne61_prime`, `enforced_12bit_range_blocks_quotient_shift` | [`MystiqueSoundnessExtractor.lean`](VerifiedMystique/MystiqueSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Modular Wrap-Around in `B2A` When `2^k ≥ p` ([`BitDecompB2AConversion.lean`](VerifiedMystique/BitDecompB2AConversion.lean))**:
   - **Open Problem During Verification**: When converting `k` boolean bits `(b_0, ..., b_{k-1})` into prime field `𝔽_p` (`p` ~61-bit Mersenne prime `2^{61} - 1`), if `k ≥ 61` then `∑_{i < k} 2^i b_i` can exceed `p` and alias two distinct bitstrings to the same `𝔽_p` value!
   - **Our Solution**: We prove `∑_{i < k} 2^i b_i ≤ 2^k - 1 < p` whenever `2^k ≤ p` (`k ≤ 60` for `p = 2^{61} - 1`), guaranteeing injective no-wrap embedding!
2. **Why Proving `q = ⌊x / 2^d⌋` Needs Only `d` Range Bits Instead of `k` Division Gates ([`FixedPointTruncationProof.lean`](VerifiedMystique/FixedPointTruncationProof.lean))**:
   - **Open Problem During Verification**: Computing floor division `x / 2^d` inside boolean circuits requires full `k`-bit bit-extraction.
   - **Our Solution**: Proving `x - 2^d · q ∈ [0, 2^d)` via `d` authenticated remainder bits (`d = 12` vs `k = 60`, **`5×` fewer** bit commitments!) uniquely locks `q = x / 2^d`, and our counterexample proves `rem < 2^d` cannot be dropped!

## Scope

This repository mechanizes Mystique's `sVOLE` IT-MAC linear homomorphisms, weighted `B2A` bit-decomposition bounds, `d`-bit quotient-remainder truncation uniqueness, and unbounded-remainder forgery counterexamples.

## Axiom Audit

[`VerifiedMystique/Audit/Axioms.lean`](VerifiedMystique/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedMystique/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_mystique,
  author       = {Xu, Hao},
  title        = {{Verified Mystique}: A {Lean~4} Formalization of Subfield-VOLE IT-MAC Homomorphic Linear Commitments, Arithmetic-to-Boolean Bit-Decomposition Consistency, Public-Private Matrix-Multiplication Gate Compression, and Carry-Omission Overflow Forgery Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-mystique}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Mystique: Efficient Conversions for Zero-Knowledge Proofs with Applications to Machine Learning* by Chenkai Weng, Kang Yang, Xiang Xie, Jonathan Katz, and Xiao Wang (30th USENIX Security Symposium — USENIX Security 2021, pp. 501–518). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
