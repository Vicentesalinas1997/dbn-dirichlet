import C0.ResidueContour
import Mathlib.Tactic

/-!
# Boundary contribution of the crossed principal parts

This module sums the directly evaluated simple-pole integrals over the
integers crossed when the saddle contour is translated by one conductor.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Interval

namespace DirichletHeat.C0.FiniteResidueBoundary

open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.ParallelogramCauchy
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.CotangentResidue
open DirichletHeat.C0.FiniteResidueShift
open DirichletHeat.C0.ResidueContour
open DirichletHeat.C0.ContourShiftAlgebra

private theorem lineDirection_mul_real_im (u : ℝ) :
    (lineDirection * (u : ℂ)).im = lineDirection.im * u := by
  simp [Complex.mul_im]

private theorem line_offset_ne_zero (c u : ℝ) (hc : c ≠ 0) :
    (c : ℂ) + lineDirection * (u : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  by_cases hu : u = 0
  · subst u
    simp at hre
    exact hc (by exact_mod_cast hre)
  · have him' : lineDirection.im * u = 0 := by
      simpa [Complex.add_im, lineDirection_mul_real_im] using him
    rcases mul_eq_zero.mp him' with hz | hz
    · exact (ne_of_gt lineDirection_im_pos) hz
    · exact hu hz

private theorem side_offset_ne_zero (m : ℕ) (c R θ : ℝ) (hR : R ≠ 0) :
    (c : ℂ) + lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have him' : lineDirection.im * R = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using him
  rcases mul_eq_zero.mp him' with hz | hz
  · exact (ne_of_gt lineDirection_im_pos) hz
  · exact hR hz

private theorem side_left_offset_ne_zero (m : ℕ) (c R θ : ℝ) (hR : R ≠ 0) :
    (c : ℂ) - lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have him' : -(lineDirection.im * R) = 0 := by
    simpa [Complex.add_im, Complex.sub_im, Complex.mul_im] using him
  rcases neg_eq_zero.mp him' with hz
  rcases mul_eq_zero.mp hz with hz | hz
  · exact (ne_of_gt lineDirection_im_pos) hz
  · exact hR hz

private theorem crossed_bounds (m M n : ℕ) (δ : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hn : n ∈ crossedPoles m M) :
    δ < (n : ℝ) ∧ (n : ℝ) < δ + (m : ℝ) := by
  have hn' := Finset.mem_Icc.mp hn
  have hlo : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn'.1
  have hhi : (n : ℝ) ≤ (M : ℝ) + (m : ℝ) := by
    exact_mod_cast hn'.2
  constructor <;> linarith

/-- The four finite boundary integrals of the principal parts subtracted
from the Gaussian-weighted cotangent kernel. -/
def principalPartBoundary (m M : ℕ) (χ : DirichletCharacter ℂ m)
    (δ R : ℝ) : ℂ :=
  ((∫ u : ℝ in -R..R, pG m δ (principalPart m M χ δ) (u, 1)) -
      ∫ u : ℝ in -R..R, pG m δ (principalPart m M χ δ) (u, 0)) +
    (∫ θ : ℝ in 0..1, pF m δ (principalPart m M χ δ) (R, θ)) -
      ∫ θ : ℝ in 0..1, pF m δ (principalPart m M χ δ) (-R, θ)

private def poleBoundaryContribution (m : ℕ) (r : ℂ) (δ R : ℝ) (n : ℕ) : ℂ :=
  r * unitPoleBoundary m (δ - (n : ℝ)) R

private theorem sum_sub_add_sub {ι : Type*} (S : Finset ι)
    (f g h k : ι → ℂ) :
    ((∑ i ∈ S, f i) - (∑ i ∈ S, g i) + (∑ i ∈ S, h i)) -
        (∑ i ∈ S, k i) =
      ∑ i ∈ S, (f i - g i + h i - k i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

theorem top_term_intervalIntegrable
    (m M n : ℕ) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hn : n ∈ crossedPoles m M) :
    IntervalIntegrable
      (fun u : ℝ => pG m δ (fun z => incompleteResidueSummand m χ δ n /
        (z - (n : ℂ))) (u, 1)) volume (-R) R := by
  have hb := crossed_bounds m M n δ hδ₀ hδ₁ hn
  have hc : δ + (m : ℝ) - (n : ℝ) ≠ 0 := by linarith
  have hbase := affine_rational_intervalIntegrable
    ((δ + (m : ℝ) - (n : ℝ) : ℝ) : ℂ) lineDirection (-R) R
    (by
      intro u hu
      have h := line_offset_ne_zero _ u hc
      simpa [add_comm] using h)
  have hscaled := hbase.const_mul
    (-incompleteResidueSummand m χ δ n)
  apply hscaled.congr_ae
  filter_upwards with u
  have hden : pMap m δ (u, 1) - (n : ℂ) =
      lineDirection * (u : ℂ) + ((δ + (m : ℝ) - (n : ℝ) : ℝ) : ℂ) := by
    simp [pMap]
    push_cast
    ring
  rw [show pG m δ (fun z => incompleteResidueSummand m χ δ n /
      (z - (n : ℂ))) (u, 1) =
      -lineDirection * (incompleteResidueSummand m χ δ n /
        (pMap m δ (u, 1) - (n : ℂ))) by rfl, hden]
  ring

theorem bottom_term_intervalIntegrable
    (m M n : ℕ) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hn : n ∈ crossedPoles m M) :
    IntervalIntegrable
      (fun u : ℝ => pG m δ (fun z => incompleteResidueSummand m χ δ n /
        (z - (n : ℂ))) (u, 0)) volume (-R) R := by
  have hb := crossed_bounds m M n δ hδ₀ hδ₁ hn
  have hc : δ - (n : ℝ) ≠ 0 := by linarith
  have hbase := affine_rational_intervalIntegrable
    ((δ - (n : ℝ) : ℝ) : ℂ) lineDirection (-R) R
    (by
      intro u hu
      have h := line_offset_ne_zero _ u hc
      simpa [add_comm] using h)
  have hscaled := hbase.const_mul
    (-incompleteResidueSummand m χ δ n)
  apply hscaled.congr_ae
  filter_upwards with u
  have hden : pMap m δ (u, 0) - (n : ℂ) =
      lineDirection * (u : ℂ) + ((δ - (n : ℝ) : ℝ) : ℂ) := by
    simp [pMap]
    push_cast
    ring
  rw [show pG m δ (fun z => incompleteResidueSummand m χ δ n /
      (z - (n : ℂ))) (u, 0) =
      -lineDirection * (incompleteResidueSummand m χ δ n /
        (pMap m δ (u, 0) - (n : ℂ))) by rfl, hden]
  ring

theorem right_term_intervalIntegrable
    (m M n : ℕ) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hn : n ∈ crossedPoles m M) (hR : 0 < R) :
    IntervalIntegrable
      (fun θ : ℝ => pF m δ (fun z => incompleteResidueSummand m χ δ n /
        (z - (n : ℂ))) (R, θ)) volume 0 1 := by
  have hbase := affine_rational_intervalIntegrable
    (((δ - (n : ℝ) : ℝ) : ℂ) + lineDirection * (R : ℂ)) (m : ℂ) 0 1
    (by
      intro θ hθ
      simpa [add_assoc, add_comm, add_left_comm] using
        side_offset_ne_zero m (δ - (n : ℝ)) R θ (ne_of_gt hR))
  have hscaled := hbase.const_mul (incompleteResidueSummand m χ δ n)
  apply hscaled.congr_ae
  filter_upwards with θ
  have hden : pMap m δ (R, θ) - (n : ℂ) =
      (m : ℂ) * (θ : ℂ) +
        (((δ - (n : ℝ) : ℝ) : ℂ) + lineDirection * (R : ℂ)) := by
    simp [pMap]
    push_cast
    ring
  calc
    (incompleteResidueSummand m χ δ n) *
        ((m : ℂ) / ((m : ℂ) * (θ : ℂ) +
          (((δ - (n : ℝ) : ℝ) : ℂ) + lineDirection * (R : ℂ)))) =
      (incompleteResidueSummand m χ δ n) *
        ((m : ℂ) / (pMap m δ (R, θ) - (n : ℂ))) := by rw [hden]
    _ = pF m δ (fun z => incompleteResidueSummand m χ δ n /
        (z - (n : ℂ))) (R, θ) := by
      simp [pF]
      ring

theorem left_term_intervalIntegrable
    (m M n : ℕ) (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hn : n ∈ crossedPoles m M) (hR : 0 < R) :
    IntervalIntegrable
      (fun θ : ℝ => pF m δ (fun z => incompleteResidueSummand m χ δ n /
        (z - (n : ℂ))) (-R, θ)) volume 0 1 := by
  have hbase := affine_rational_intervalIntegrable
    (((δ - (n : ℝ) : ℝ) : ℂ) - lineDirection * (R : ℂ)) (m : ℂ) 0 1
    (by
      intro θ hθ
      simpa [add_assoc, add_comm, add_left_comm] using
        side_left_offset_ne_zero m (δ - (n : ℝ)) R θ (ne_of_gt hR))
  have hscaled := hbase.const_mul (incompleteResidueSummand m χ δ n)
  apply hscaled.congr_ae
  filter_upwards with θ
  have hden : pMap m δ (-R, θ) - (n : ℂ) =
      (m : ℂ) * (θ : ℂ) +
        (((δ - (n : ℝ) : ℝ) : ℂ) - lineDirection * (R : ℂ)) := by
    simp [pMap]
    push_cast
    ring
  calc
    (incompleteResidueSummand m χ δ n) *
        ((m : ℂ) / ((m : ℂ) * (θ : ℂ) +
          (((δ - (n : ℝ) : ℝ) : ℂ) - lineDirection * (R : ℂ)))) =
      (incompleteResidueSummand m χ δ n) *
        ((m : ℂ) / (pMap m δ (-R, θ) - (n : ℂ))) := by rw [hden]
    _ = pF m δ (fun z => incompleteResidueSummand m χ δ n /
        (z - (n : ℂ))) (-R, θ) := by
      simp [pF]
      ring

/-- Additivity of the boundary integral reduces the principal parts to the
sum of their individual simple-pole contributions. -/
theorem principalPartBoundary_eq_sum (m M : ℕ)
    (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hR : 0 < R) :
    principalPartBoundary m M χ δ R =
      ∑ n ∈ crossedPoles m M,
        poleBoundaryContribution m (incompleteResidueSummand m χ δ n) δ R n := by
  classical
  let S := crossedPoles m M
  have htopInt : ∀ n ∈ S,
      IntervalIntegrable
        (fun u : ℝ => pG m δ (fun z => incompleteResidueSummand m χ δ n /
          (z - (n : ℂ))) (u, 1)) volume (-R) R := by
    intro n hn
    exact top_term_intervalIntegrable m M n χ δ R hδ₀ hδ₁ hn
  have hbottomInt : ∀ n ∈ S,
      IntervalIntegrable
        (fun u : ℝ => pG m δ (fun z => incompleteResidueSummand m χ δ n /
          (z - (n : ℂ))) (u, 0)) volume (-R) R := by
    intro n hn
    exact bottom_term_intervalIntegrable m M n χ δ R hδ₀ hδ₁ hn
  have hrightInt : ∀ n ∈ S,
      IntervalIntegrable
        (fun θ : ℝ => pF m δ (fun z => incompleteResidueSummand m χ δ n /
          (z - (n : ℂ))) (R, θ)) volume 0 1 := by
    intro n hn
    exact right_term_intervalIntegrable m M n χ δ R hδ₀ hδ₁ hn hR
  have hleftInt : ∀ n ∈ S,
      IntervalIntegrable
        (fun θ : ℝ => pF m δ (fun z => incompleteResidueSummand m χ δ n /
          (z - (n : ℂ))) (-R, θ)) volume 0 1 := by
    intro n hn
    exact left_term_intervalIntegrable m M n χ δ R hδ₀ hδ₁ hn hR
  have htopFun : (fun u : ℝ => pG m δ (principalPart m M χ δ) (u, 1)) =
      fun u => ∑ n ∈ S, pG m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 1) := by
    funext u
    simp [pG, pMap, principalPart, S, Finset.mul_sum]
  have hbottomFun : (fun u : ℝ => pG m δ (principalPart m M χ δ) (u, 0)) =
      fun u => ∑ n ∈ S, pG m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 0) := by
    funext u
    simp [pG, pMap, principalPart, S, Finset.mul_sum]
  have hrightFun : (fun θ : ℝ => pF m δ (principalPart m M χ δ) (R, θ)) =
      fun θ => ∑ n ∈ S, pF m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (R, θ) := by
    funext θ
    simp [pF, pMap, principalPart, S, Finset.mul_sum]
  have hleftFun : (fun θ : ℝ => pF m δ (principalPart m M χ δ) (-R, θ)) =
      fun θ => ∑ n ∈ S, pF m δ
        (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (-R, θ) := by
    funext θ
    simp [pF, pMap, principalPart, S, Finset.mul_sum]
  have htop : (∫ u : ℝ in -R..R,
        pG m δ (principalPart m M χ δ) (u, 1)) =
      ∑ n ∈ S, ∫ u : ℝ in -R..R,
        pG m δ (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 1) := by
    rw [htopFun, intervalIntegral.integral_finsetSum htopInt]
  have hbottom : (∫ u : ℝ in -R..R,
        pG m δ (principalPart m M χ δ) (u, 0)) =
      ∑ n ∈ S, ∫ u : ℝ in -R..R,
        pG m δ (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 0) := by
    rw [hbottomFun, intervalIntegral.integral_finsetSum hbottomInt]
  have hright : (∫ θ : ℝ in 0..1,
        pF m δ (principalPart m M χ δ) (R, θ)) =
      ∑ n ∈ S, ∫ θ : ℝ in 0..1,
        pF m δ (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (R, θ) := by
    rw [hrightFun, intervalIntegral.integral_finsetSum hrightInt]
  have hleft : (∫ θ : ℝ in 0..1,
        pF m δ (principalPart m M χ δ) (-R, θ)) =
      ∑ n ∈ S, ∫ θ : ℝ in 0..1,
        pF m δ (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (-R, θ) := by
    rw [hleftFun, intervalIntegral.integral_finsetSum hleftInt]
  rw [principalPartBoundary, htop, hbottom, hright, hleft]
  rw [sum_sub_add_sub]
  apply Finset.sum_congr rfl
  intro n hn
  let a : ℝ := δ - (n : ℝ)
  -- The boundary contribution is the residue times the unit-pole boundary.
  have hcontribution :
      ((∫ u : ℝ in -R..R, pG m δ
          (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 1)) -
        ∫ u : ℝ in -R..R, pG m δ
          (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (u, 0)) +
        (∫ θ : ℝ in 0..1, pF m δ
          (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (R, θ)) -
        ∫ θ : ℝ in 0..1, pF m δ
          (fun z => incompleteResidueSummand m χ δ n / (z - (n : ℂ))) (-R, θ) =
      poleBoundaryContribution m (incompleteResidueSummand m χ δ n) δ R n := by
    have htopDen (u : ℝ) : pMap m δ (u, 1) - (n : ℂ) =
        (((a + (m : ℝ)) : ℝ) : ℂ) + lineDirection * (u : ℂ) := by
      simp [pMap, a]
      push_cast
      ring
    have hbottomDen (u : ℝ) : pMap m δ (u, 0) - (n : ℂ) =
        (a : ℂ) + lineDirection * (u : ℂ) := by
      simp [pMap, a]
      push_cast
      ring
    have hrightDen (θ : ℝ) : pMap m δ (R, θ) - (n : ℂ) =
        (a : ℂ) + lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ) := by
      simp [pMap, a]
      push_cast
      ring
    have hleftDen (θ : ℝ) : pMap m δ (-R, θ) - (n : ℂ) =
        (a : ℂ) - lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ) := by
      simp [pMap, a]
      push_cast
      ring
    have htopI : (∫ u : ℝ in -R..R,
        pG m δ (fun z => incompleteResidueSummand m χ δ n /
          (z - (n : ℂ))) (u, 1)) =
      incompleteResidueSummand m χ δ n *
        (∫ u : ℝ in -R..R,
          -lineDirection /
            ((((a + (m : ℝ)) : ℝ) : ℂ) + lineDirection * (u : ℂ))) := by
      calc
        _ = ∫ u : ℝ in -R..R, incompleteResidueSummand m χ δ n *
            (-lineDirection /
              ((((a + (m : ℝ)) : ℝ) : ℂ) + lineDirection * (u : ℂ))) := by
          apply intervalIntegral.integral_congr
          intro u hu
          change -lineDirection * (incompleteResidueSummand m χ δ n /
              (pMap m δ (u, 1) - (n : ℂ))) = _
          rw [htopDen]
          ring
        _ = _ := by rw [intervalIntegral.integral_const_mul]
    have hbottomI : (∫ u : ℝ in -R..R,
        pG m δ (fun z => incompleteResidueSummand m χ δ n /
          (z - (n : ℂ))) (u, 0)) =
      incompleteResidueSummand m χ δ n *
        (∫ u : ℝ in -R..R,
          -lineDirection / ((a : ℂ) + lineDirection * (u : ℂ))) := by
      calc
        _ = ∫ u : ℝ in -R..R, incompleteResidueSummand m χ δ n *
            (-lineDirection / ((a : ℂ) + lineDirection * (u : ℂ))) := by
          apply intervalIntegral.integral_congr
          intro u hu
          change -lineDirection * (incompleteResidueSummand m χ δ n /
              (pMap m δ (u, 0) - (n : ℂ))) = _
          rw [hbottomDen]
          ring
        _ = _ := by rw [intervalIntegral.integral_const_mul]
    have hrightI : (∫ θ : ℝ in 0..1,
        pF m δ (fun z => incompleteResidueSummand m χ δ n /
          (z - (n : ℂ))) (R, θ)) =
      incompleteResidueSummand m χ δ n *
        (∫ θ : ℝ in 0..1,
          (m : ℂ) /
            ((a : ℂ) + lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ))) := by
      calc
        _ = ∫ θ : ℝ in 0..1, incompleteResidueSummand m χ δ n *
            ((m : ℂ) /
              ((a : ℂ) + lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ))) := by
          apply intervalIntegral.integral_congr
          intro θ hθ
          change (m : ℂ) * (incompleteResidueSummand m χ δ n /
              (pMap m δ (R, θ) - (n : ℂ))) = _
          rw [hrightDen]
          ring
        _ = _ := by rw [intervalIntegral.integral_const_mul]
    have hleftI : (∫ θ : ℝ in 0..1,
        pF m δ (fun z => incompleteResidueSummand m χ δ n /
          (z - (n : ℂ))) (-R, θ)) =
      incompleteResidueSummand m χ δ n *
        (∫ θ : ℝ in 0..1,
          (m : ℂ) /
            ((a : ℂ) - lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ))) := by
      calc
        _ = ∫ θ : ℝ in 0..1, incompleteResidueSummand m χ δ n *
            ((m : ℂ) /
              ((a : ℂ) - lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ))) := by
          apply intervalIntegral.integral_congr
          intro θ hθ
          change (m : ℂ) * (incompleteResidueSummand m χ δ n /
              (pMap m δ (-R, θ) - (n : ℂ))) = _
          rw [hleftDen]
          ring
        _ = _ := by rw [intervalIntegral.integral_const_mul]
    rw [htopI, hbottomI, hrightI, hleftI]
    simp [poleBoundaryContribution, unitPoleBoundary, a]
    ring
  simpa [poleBoundaryContribution] using hcontribution

/-- The total principal-part boundary integral is the incomplete residue
sum multiplied by `-2πi`, with the orientation used in the contour shift. -/
theorem principalPartBoundary_eq_residueSum (m M : ℕ)
    (χ : DirichletCharacter ℂ m) (δ R : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hR : 0 < R) :
    principalPartBoundary m M χ δ R =
      -2 * (Real.pi : ℂ) * Complex.I * incompleteResidueSum m M χ δ := by
  rw [principalPartBoundary_eq_sum m M χ δ R hδ₀ hδ₁ hR]
  have hterm : ∀ n ∈ crossedPoles m M,
      poleBoundaryContribution m (incompleteResidueSummand m χ δ n) δ R n =
        (-2 * (Real.pi : ℂ) * Complex.I) * incompleteResidueSummand m χ δ n := by
    intro n hn
    have hb := crossed_bounds m M n δ hδ₀ hδ₁ hn
    have hn' := Finset.mem_Icc.mp hn
    have hm : 0 < m := by omega
    rw [poleBoundaryContribution,
      unitPoleBoundary_eq_neg_two_pi_I m hm (δ - (n : ℝ)) R
        (by linarith) (by linarith) hR]
    ring
  calc
    _ = ∑ n ∈ crossedPoles m M,
        (-2 * (Real.pi : ℂ) * Complex.I) * incompleteResidueSummand m χ δ n := by
      apply Finset.sum_congr rfl
      intro n hn
      exact hterm n hn
    _ = -2 * (Real.pi : ℂ) * Complex.I * incompleteResidueSum m M χ δ := by
      simp only [incompleteResidueSum, crossedPoles]
      rw [← Finset.mul_sum]

#print axioms principalPartBoundary_eq_residueSum

end DirichletHeat.C0.FiniteResidueBoundary

end
