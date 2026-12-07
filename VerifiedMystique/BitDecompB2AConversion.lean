import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mystique Boolean-to-arithmetic conversion

Mystique (Weng, Yang, Xie, Katz, Wang, USENIX Security 2021) converts an
authenticated bit vector into an arithmetic value by a public weighted sum
of powers of two. Each bit `b i` is an IT-MAC share `M i = K i + Δ * b i`.
Linearity of the MAC gives the reconstructed share with no extra messages.

The field is the Mersenne prime `p = 2^61 - 1`. A tensor of at most 60 bits
has integer value at most `2^60 - 1`, which sits strictly below `p`, so the
power-of-two sum does not wrap.
-/

namespace VerifiedMystique.BitDecompB2AConversion

/-- Weighted power-of-two combination of IT-MAC bit shares. -/
theorem b2a_power_of_two_mac_combination
    {R : Type*} [CommRing R] (k : ℕ) (Δ : R) (M K b : ℕ → R)
    (h : ∀ i ∈ Finset.range k, M i = K i + Δ * b i) :
    (∑ i ∈ Finset.range k, (2 : R) ^ i * M i) =
      (∑ i ∈ Finset.range k, (2 : R) ^ i * K i) +
        Δ * (∑ i ∈ Finset.range k, (2 : R) ^ i * b i) := by
  have hrewrite :
      (∑ i ∈ Finset.range k, (2 : R) ^ i * M i) =
        ∑ i ∈ Finset.range k, (2 : R) ^ i * (K i + Δ * b i) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [h i hi]
  rw [hrewrite]
  have hsplit :
      (∑ i ∈ Finset.range k, (2 : R) ^ i * (K i + Δ * b i)) =
        ∑ i ∈ Finset.range k,
          ((2 : R) ^ i * K i + (2 : R) ^ i * (Δ * b i)) := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    ring
  rw [hsplit, Finset.sum_add_distrib]
  have hfactor :
      (∑ i ∈ Finset.range k, (2 : R) ^ i * (Δ * b i)) =
        ∑ i ∈ Finset.range k, Δ * ((2 : R) ^ i * b i) := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    ring
  rw [hfactor, ← Finset.mul_sum]

/-- A `{0,1}`-coefficient binary expansion is strictly less than `2^k`. -/
theorem binary_expansion_upper_bound
    (k : ℕ) (b : ℕ → ℕ) (hb : ∀ i < k, b i ≤ 1) :
    (∑ i ∈ Finset.range k, 2 ^ i * b i) < 2 ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hprev : (∑ i ∈ Finset.range k, 2 ^ i * b i) < 2 ^ k := by
      apply ih
      intro i hi
      exact hb i (Nat.lt_succ_of_lt hi)
    have hbit : 2 ^ k * b k ≤ 2 ^ k := by
      have hbk : b k ≤ 1 := hb k (Nat.lt_succ_self k)
      have hmul : 2 ^ k * b k ≤ 2 ^ k * 1 := Nat.mul_le_mul_left (2 ^ k) hbk
      simpa [Nat.mul_one] using hmul
    have hsum_le : (∑ i ∈ Finset.range k, 2 ^ i * b i) ≤ 2 ^ k - 1 :=
      Nat.le_sub_one_of_lt hprev
    have hadd :
        (∑ i ∈ Finset.range k, 2 ^ i * b i) + 2 ^ k * b k ≤ (2 ^ k - 1) + 2 ^ k :=
      Nat.add_le_add hsum_le hbit
    have hpow : (2 ^ k - 1) + 2 ^ k < 2 ^ (k + 1) := by omega
    exact Nat.lt_of_le_of_lt hadd hpow

/-- A tensor of at most 60 bits is strictly below the Mersenne prime `2^61 - 1`. -/
theorem sixty_bit_tensor_never_wraps_mersenne61_prime (k : ℕ) (hk : k ≤ 60) :
    2 ^ k - 1 < 2 ^ 61 - 1 := by
  have hpow : 2 ^ k ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hk
  omega

/-- The quadratic authentication constraint forces a bit in `{0, 1}`. -/
theorem boolean_bit_auth_constraint (b : ℤ) :
    b * (1 - b) = 0 ↔ b = 0 ∨ b = 1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · left
      exact h0
    · right
      omega
  · intro h
    rcases h with rfl | rfl <;> ring

/-- Arithmetic encoding of XOR on bits: `a XOR b = a + b - 2ab`. -/
theorem xor_in_arithmetic_field {R : Type*} [CommRing R] :
    ((0 + 0 - 2 * (0 : R) * 0) = 0) ∧
      ((1 + 1 - 2 * (1 : R) * 1) = 0) ∧
        ((1 + 0 - 2 * (1 : R) * 0) = 1) ∧
          ((0 + 1 - 2 * (0 : R) * 1) = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end VerifiedMystique.BitDecompB2AConversion
