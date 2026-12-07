import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Mystique soundness: truncation forgery and IT-MAC key extraction

Mystique (Weng, Yang, Xie, Katz, Wang, USENIX Security 2021) truncates a
fixed-point value by proving `x = D * q + r` with `0 ≤ r < D`. Dropping the
upper bound `r < D` lets a prover move an active neuron output into the
remainder. An information-theoretic MAC `M = K + Δ * x` is sound in the
other direction: a second valid tag on a different input determines the
secret verifier key `Δ`.
-/

namespace VerifiedMystique.MystiqueSoundnessExtractor

/-- For `D = 4096` (`d = 12`) and `x = 4096 * 10 + 100 = 41060` (true
quotient `q = 10`), the checks `x = D * q' + r'` and `0 ≤ r'` alone accept
`q' = 0 ≠ 10` with `r' = 41060`. -/
theorem omitting_remainder_upper_bound_allows_arbitrary_quotient_shift :
    (41060 : ℤ) = (4096 : ℤ) * 0 + 41060 ∧
      0 ≤ (41060 : ℤ) ∧
      (0 : ℤ) ≠ 10 := by
  decide

/-- A valid tag `M = K + Δ * x` and a forgery `M' = K + Δ * x'` on `x' ≠ x`
give `M' - M = Δ * (x' - x)`. Any other candidate `Δ' ≠ Δ` fails that gap. -/
theorem itmac_forgery_uniquely_exposes_secret_verifier_key_delta
    {R : Type*} [CommRing R] [IsDomain R]
    {Δ K x M x' M' Δ' : R}
    (hM : M = K + Δ * x)
    (hM' : M' = K + Δ * x')
    (hne : x' ≠ x)
    (hΔ' : Δ' ≠ Δ) :
    M' - M = Δ * (x' - x) ∧ Δ' * (x' - x) ≠ Δ * (x' - x) := by
  refine ⟨?_, ?_⟩
  · rw [hM, hM']
    ring
  · intro hEq
    exact hΔ' (mul_right_cancel₀ (sub_ne_zero.mpr hne) hEq)

/-- `x1 = 0` and `x2 = 2^61 - 1` are distinct, both below `2^62`, and
congruent modulo the Mersenne prime `p = 2^61 - 1`. -/
theorem oversized_62_bit_b2a_wraps_mersenne61_prime :
    (0 : ℕ) ≠ 2 ^ 61 - 1 ∧
      (0 : ℕ) % (2 ^ 61 - 1) = (2 ^ 61 - 1) % (2 ^ 61 - 1) ∧
      2 ^ 61 - 1 < 2 ^ 62 := by
  decide

/-- Enforcing a 12-bit remainder (`D = 4096`) rejects the shifted remainder
`41060`. -/
theorem enforced_12bit_range_blocks_quotient_shift :
    ¬ (41060 : ℤ) < (4096 : ℤ) := by
  decide

end VerifiedMystique.MystiqueSoundnessExtractor
