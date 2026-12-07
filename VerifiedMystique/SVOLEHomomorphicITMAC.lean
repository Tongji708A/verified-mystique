import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Mystique sVOLE information-theoretic MACs

Mystique (Weng, Yang, Xie, Katz, Wang, USENIX Security 2021) authenticates
secret values with an information-theoretic MAC (IT-MAC) produced by
subspace VOLE (`sVOLE`).

The prover holds an authenticated value `(x, M)`. The verifier holds the
global key `Δ` and the local key `K`. The invariant is

  `M = K + Δ * x`.

Public linear combinations of authenticated values stay authenticated with
no prover interaction and no extra network bits: addition, public scaling,
a public constant shift, and a whole public-weight dot product (one CNN
layer) are all local rewrites of this equation.
-/

namespace VerifiedMystique.SVOLEHomomorphicITMAC

variable {R : Type*} [CommRing R]

/-- IT-MAC invariant. Prover holds `(x, M)`; verifier holds `(Δ, K)`. -/
def validMAC (Δ x M K : R) : Prop :=
  M = K + Δ * x

/-- Addition of two authenticated values is local on both sides. -/
theorem itmac_additive_homomorphism
    {Δ x1 M1 K1 x2 M2 K2 : R}
    (h1 : validMAC Δ x1 M1 K1) (h2 : validMAC Δ x2 M2 K2) :
    validMAC Δ (x1 + x2) (M1 + M2) (K1 + K2) := by
  unfold validMAC at *
  rw [h1, h2]
  ring

/-- Multiplication by a public scalar `c` is local on both sides. -/
theorem itmac_public_scalar_homomorphism
    {Δ x M K c : R} (h : validMAC Δ x M K) :
    validMAC Δ (c * x) (c * M) (c * K) := by
  unfold validMAC at *
  rw [h]
  ring

/-- Adding a public bias `c` needs no prover message: only `K` moves by `Δ * c`. -/
theorem itmac_public_constant_shift
    {Δ x M K c : R} (h : validMAC Δ x M K) :
    validMAC Δ (x + c) M (K - Δ * c) := by
  unfold validMAC at *
  rw [h]
  ring

/-- Pull a public scalar out of a finite sum. -/
theorem finset_mul_sum (a : R) (f : ℕ → R) (idx : Finset ℕ) :
    ∑ i ∈ idx, a * f i = a * ∑ i ∈ idx, f i := by
  induction idx using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    ring
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ih]
    ring

/-- A public-weight dot product (one CNN layer) is a 0-byte local check. -/
theorem itmac_finset_public_weight_dot_product
    {Δ : R} {idx : Finset ℕ} {w x M K : ℕ → R}
    (h : ∀ i ∈ idx, validMAC Δ (x i) (M i) (K i)) :
    validMAC Δ
      (∑ i ∈ idx, w i * x i)
      (∑ i ∈ idx, w i * M i)
      (∑ i ∈ idx, w i * K i) := by
  unfold validMAC at *
  calc
    ∑ i ∈ idx, w i * M i
        = ∑ i ∈ idx, w i * (K i + Δ * x i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [h i hi]
      _ = ∑ i ∈ idx, (w i * K i + w i * (Δ * x i)) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          ring
      _ = (∑ i ∈ idx, w i * K i) + ∑ i ∈ idx, w i * (Δ * x i) := by
          rw [Finset.sum_add_distrib]
      _ = (∑ i ∈ idx, w i * K i) + ∑ i ∈ idx, Δ * (w i * x i) := by
          refine congrArg (fun t => (∑ i ∈ idx, w i * K i) + t) ?_
          refine Finset.sum_congr rfl ?_
          intro i _hi
          ring
      _ = (∑ i ∈ idx, w i * K i) + Δ * ∑ i ∈ idx, w i * x i := by
          rw [finset_mul_sum]

/-- If the opened MAC matches the verifier key, the authenticated value is a `Δ`-multiple of zero. -/
theorem authenticated_zero_check
    {Δ x M K : R} (h : validMAC Δ x M K) (hMK : M = K) :
    Δ * x = 0 := by
  unfold validMAC at h
  calc
    Δ * x = (K + Δ * x) - K := by ring
    _ = M - K := by rw [← h]
    _ = 0 := by rw [hMK]; ring

end VerifiedMystique.SVOLEHomomorphicITMAC
