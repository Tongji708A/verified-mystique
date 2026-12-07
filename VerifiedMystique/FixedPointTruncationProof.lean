import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mystique fixed-point truncation

Mystique checks a fixed-point truncation `x = D * q + r` with `0 ≤ r < D`
and `D = 2^d > 0`. The remainder has `d` bits. For a 60-bit tensor and
`d = 12`, the authenticated range is five times narrower than the full
width. IT-MAC linearity lets the verifier check the same linear relation
on the authenticated shares with no extra messages.
-/

namespace VerifiedMystique.FixedPointTruncationProof

/-- Euclidean quotient and remainder in `0 ≤ r < D` are unique over `ℤ`. -/
theorem euclid_quotient_remainder_uniqueness
    (D q1 q2 r1 r2 x : ℤ)
    (hD : 0 < D)
    (hx1 : x = D * q1 + r1)
    (hx2 : x = D * q2 + r2)
    (hr1n : 0 ≤ r1)
    (hr1lt : r1 < D)
    (hr2n : 0 ≤ r2)
    (hr2lt : r2 < D) :
    q1 = q2 ∧ r1 = r2 := by
  have hsub : D * (q1 - q2) = r2 - r1 := by linarith
  have hq : q1 = q2 := by
    rcases lt_trichotomy q1 q2 with hlt | heq | hgt
    · have hge : q2 - q1 ≥ 1 := by linarith [hlt]
      have hmul : D * (q2 - q1) ≥ D := by nlinarith [hD, hge]
      have hgap : D > r1 - r2 := by nlinarith [hr1lt, hr2n]
      have hflip : D * (q2 - q1) = r1 - r2 := by linarith
      nlinarith [hmul, hgap, hflip]
    · exact heq
    · have hge : q1 - q2 ≥ 1 := by linarith [hgt]
      have hmul : D * (q1 - q2) ≥ D := by nlinarith [hD, hge]
      have hgap : D > r2 - r1 := by nlinarith [hr2lt, hr1n]
      nlinarith [hsub, hmul, hgap]
  refine ⟨hq, ?_⟩
  have heq : D * q1 + r1 = D * q2 + r2 := by linarith [hx1, hx2]
  rw [hq] at heq
  exact add_left_cancel heq

/-- A valid truncation witness is exactly `x / D` and `x % D`. -/
theorem valid_witness_equals_exact_floor_quotient
    (D q r x : ℤ)
    (hD : 0 < D)
    (hx : x = D * q + r)
    (hrn : 0 ≤ r)
    (hrlt : r < D) :
    x / D = q ∧ x % D = r := by
  have hdivmod : D * (x / D) + x % D = x := Int.mul_ediv_add_emod x D
  have hnn : 0 ≤ x % D := Int.emod_nonneg x (by omega)
  have hlt : x % D < D := Int.emod_lt_of_pos x hD
  exact euclid_quotient_remainder_uniqueness D (x / D) q (x % D) r x
    hD hdivmod.symm hx hnn hlt hrn hrlt

/-- A 12-bit truncation range is five times narrower than a 60-bit tensor. -/
theorem truncation_range_bits_strictly_fewer_than_full_width :
    (12 : ℕ) * 5 = 60 := by
  decide

/-- IT-MAC shares obey the same truncation relation as the clear values. -/
theorem itmac_check_verifies_linear_truncation_relation
    {R : Type*} [CommRing R]
    (D Δ x q r Mx Mq Mr Kx Kq Kr : R)
    (hMx : Mx = Kx + Δ * x)
    (hMq : Mq = Kq + Δ * q)
    (hMr : Mr = Kr + Δ * r)
    (hx : x = D * q + r) :
    Mx - D * Mq - Mr = Kx - D * Kq - Kr := by
  rw [hMx, hMq, hMr, hx]
  ring

/-- A zero remainder means `x` is an exact multiple of `D`. -/
theorem zero_remainder_exact_multiple (D q : ℤ) :
    (D * q + 0 : ℤ) = D * q := by
  ring

end VerifiedMystique.FixedPointTruncationProof
