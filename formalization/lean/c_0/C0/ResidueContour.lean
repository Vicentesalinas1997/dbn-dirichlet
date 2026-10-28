import C0.FiniteResidueShift
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# The integral of a simple pole around the finite saddle parallelogram

The boundary integral is evaluated directly from logarithmic primitives.
This avoids postulating a residue theorem as an extra input to the
formalization.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Interval

namespace DirichletHeat.C0.ResidueContour

open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.ContourShiftAlgebra
open ComplexOrder

private theorem slitPlane_ne_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) : z ≠ 0 := by
  intro hzero
  apply (Complex.mem_slitPlane_iff_not_le_zero.mp hz)
  rw [hzero]

private theorem slitPlane_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  intro hle
  exact hz (Complex.le_def.mp hle).2

private theorem slitPlane_of_real_pos {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  intro hle
  have hre := (Complex.le_def.mp hle).1
  have hre' : x ≤ 0 := by simpa using hre
  linarith

private theorem affine_hasDerivAt (A B : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => B * (y : ℂ) + A) B x := by
  have h := (hasDerivAt_id (x : ℂ)).const_mul B
  have h' := h.add_const A
  have h'' := h'.comp_ofReal
  convert h'' using 1 <;> simp

/-- A rational affine integrand is integrable on a compact interval as soon
as its denominator does not vanish there. -/
theorem affine_rational_intervalIntegrable (A B : ℂ) (a b : ℝ)
    (hne : ∀ x ∈ Set.uIcc a b, B * (x : ℂ) + A ≠ 0) :
    IntervalIntegrable (fun x : ℝ => B / (B * (x : ℂ) + A)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.div (by fun_prop)
  intro x hx
  exact hne x hx

/-- Integration of the logarithmic derivative along a straight segment
which does not meet the logarithm's branch cut. -/
theorem affineLog_integral (A B : ℂ) (a b : ℝ)
    (hmem : ∀ x ∈ Set.uIcc a b, B * (x : ℂ) + A ∈ Complex.slitPlane) :
    (∫ x : ℝ in a..b, B / (B * (x : ℂ) + A)) =
      Complex.log (B * (b : ℂ) + A) - Complex.log (B * (a : ℂ) + A) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact (affine_hasDerivAt A B x).clog_real (hmem x hx)
  · apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    exact slitPlane_ne_zero (hmem x hx)

private theorem log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log (-z) = Complex.log z - (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · rw [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
    simp [Complex.log_im]

private theorem log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.log (-z) = Complex.log z + (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · rw [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]
    simp [Complex.log_im]

private theorem lineDirection_re_pos : 0 < lineDirection.re := by
  rw [lineDirection_re_eq_im]
  exact lineDirection_im_pos

private theorem lineDirection_mul_real_im (u : ℝ) :
    (lineDirection * (u : ℂ)).im = lineDirection.im * u := by
  simp [Complex.mul_im]

private theorem lineDirection_mul_real_re (u : ℝ) :
    (lineDirection * (u : ℂ)).re = lineDirection.re * u := by
  simp [Complex.mul_re]

private theorem topLine_mem_slitPlane (c u : ℝ) (hc : 0 < c) :
    lineDirection * (u : ℂ) + (c : ℂ) ∈ Complex.slitPlane := by
  by_cases hu : u = 0
  · rw [hu]
    simp
    exact hc
  · apply slitPlane_of_im_ne_zero
    simpa [Complex.add_im, lineDirection_mul_real_im] using
      (mul_ne_zero lineDirection_im_pos.ne' hu)

private theorem bottomNegLine_mem_slitPlane (c u : ℝ) (hc : 0 < c) :
    -lineDirection * (u : ℂ) + (c : ℂ) ∈ Complex.slitPlane := by
  by_cases hu : u = 0
  · rw [hu]
    simp
    exact hc
  · apply slitPlane_of_im_ne_zero
    have hne : (-lineDirection.im) * u ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr lineDirection_im_pos.ne') hu
    simpa [Complex.add_im, Complex.mul_im, Complex.neg_im] using hne

private theorem sideLine_mem_slitPlane (a R θ : ℝ) (hR : 0 < R) :
    ((a : ℂ) + lineDirection * (R : ℂ) + (θ : ℂ)) ∈ Complex.slitPlane := by
  apply slitPlane_of_im_ne_zero
  simpa [Complex.add_im, lineDirection_mul_real_im] using
    (mul_ne_zero lineDirection_im_pos.ne' hR.ne')

private theorem sideLeftLine_mem_slitPlane (a R θ : ℝ) (hR : 0 < R) :
    ((a : ℂ) - lineDirection * (R : ℂ) + (θ : ℂ)) ∈ Complex.slitPlane := by
  apply slitPlane_of_im_ne_zero
  have hne : -(lineDirection.im * R) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero lineDirection_im_pos.ne' hR.ne')
  simpa [Complex.add_im, Complex.sub_im, lineDirection_mul_real_im] using hne

/-- The boundary integral of a unit simple pole at `a` around the
parallelogram whose real width is `m`. -/
def unitPoleBoundary (m : ℕ) (a R : ℝ) : ℂ :=
    ((∫ u : ℝ in -R..R,
        -lineDirection / (((a + (m : ℝ) : ℝ) : ℂ) + lineDirection * (u : ℂ)))
      - (∫ u : ℝ in -R..R,
        -lineDirection / ((a : ℂ) + lineDirection * (u : ℂ))))
      + (∫ θ : ℝ in 0..1,
          (m : ℂ) / ((a : ℂ) + lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ)))
      - (∫ θ : ℝ in 0..1,
          (m : ℂ) / ((a : ℂ) - lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ)))

/-- A simple pole strictly inside the parallelogram contributes
`-2 π i` to its positively parameterized boundary expression. -/
theorem unitPoleBoundary_eq_neg_two_pi_I (m : ℕ) (hm : 0 < m)
    (a R : ℝ) (ha : a < 0) (ham : a + (m : ℝ) > 0) (hR : 0 < R) :
    unitPoleBoundary m a R = -2 * (Real.pi : ℂ) * Complex.I := by
  let zTR : ℂ := ((a + (m : ℝ) : ℝ) : ℂ) + lineDirection * (R : ℂ)
  let zTL : ℂ := ((a + (m : ℝ) : ℝ) : ℂ) - lineDirection * (R : ℂ)
  let zBR : ℂ := (a : ℂ) + lineDirection * (R : ℂ)
  let zBL : ℂ := (a : ℂ) - lineDirection * (R : ℂ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have htop : (∫ u : ℝ in -R..R,
      lineDirection / (((a + (m : ℝ) : ℝ) : ℂ) + lineDirection * (u : ℂ))) =
      Complex.log zTR - Complex.log zTL := by
    have h := affineLog_integral ((a + (m : ℝ) : ℝ) : ℂ)
      lineDirection (-R) R
      (by
        intro u hu
        simpa [add_comm] using topLine_mem_slitPlane (a + (m : ℝ)) u
          (by linarith))
    have hTR : lineDirection * (R : ℂ) +
        ((a + (m : ℝ) : ℝ) : ℂ) = zTR := by
      dsimp [zTR]
      push_cast
      ring
    have hTL : lineDirection * ((-R : ℝ) : ℂ) +
        ((a + (m : ℝ) : ℝ) : ℂ) = zTL := by
      dsimp [zTL]
      push_cast
      ring
    have hfun : (fun u : ℝ => lineDirection /
        (lineDirection * (u : ℂ) + ((a + (m : ℝ) : ℝ) : ℂ))) =
        fun u : ℝ => lineDirection /
          (((a + (m : ℝ) : ℝ) : ℂ) + lineDirection * (u : ℂ)) := by
      funext u
      congr 1
      ring
    rw [hfun] at h
    rw [hTR, hTL] at h
    simpa [add_comm] using h
  have hbottom : (∫ u : ℝ in -R..R,
      lineDirection / ((a : ℂ) + lineDirection * (u : ℂ))) =
      Complex.log (-zBR) - Complex.log (-zBL) := by
    have h := affineLog_integral ((-a : ℝ) : ℂ) (-lineDirection) (-R) R
      (by
        intro u hu
        have hc : 0 < -a := by linarith
        simpa [mul_comm, add_comm, sub_eq_add_neg] using
          bottomNegLine_mem_slitPlane (-a) u hc)
    have hfun : (fun u : ℝ =>
        (-lineDirection) / ((-lineDirection) * (u : ℂ) + ((-a : ℝ) : ℂ))) =
        fun u : ℝ => lineDirection / ((a : ℂ) + lineDirection * (u : ℂ)) := by
      funext u
      have hden : (-lineDirection) * (u : ℂ) + ((-a : ℝ) : ℂ) =
          -((a : ℂ) + lineDirection * (u : ℂ)) := by push_cast; ring
      rw [hden]
      exact neg_div_neg_eq _ _
    have hleft : (-lineDirection) * ((-R : ℝ) : ℂ) + ((-a : ℝ) : ℂ) = -zBL := by
      dsimp [zBL]
      push_cast
      ring
    have hright : (-lineDirection) * ((R : ℝ) : ℂ) + ((-a : ℝ) : ℂ) = -zBR := by
      dsimp [zBR]
      push_cast
      ring
    rw [hfun] at h
    have hR' : -lineDirection * (R : ℂ) + ((-a : ℝ) : ℂ) = -zBR := by
      dsimp [zBR]
      push_cast
      ring
    have hL' : -lineDirection * ((-R : ℝ) : ℂ) + ((-a : ℝ) : ℂ) = -zBL := by
      dsimp [zBL]
      push_cast
      ring
    rw [hR', hL'] at h
    exact h
  have hright : (∫ θ : ℝ in 0..1,
      (m : ℂ) / ((a : ℂ) + lineDirection * (R : ℂ) +
        (m : ℂ) * (θ : ℂ))) = Complex.log zTR - Complex.log zBR := by
    have h := affineLog_integral
      ((a : ℂ) + lineDirection * (R : ℂ)) (m : ℂ) 0 1
      (by
        intro θ hθ
        have hmem := sideLine_mem_slitPlane a R ((m : ℝ) * θ) hR
        simpa [mul_comm, add_comm, add_left_comm, add_assoc] using hmem)
    have hfun : (fun θ : ℝ =>
        (m : ℂ) / ((m : ℂ) * (θ : ℂ) +
          ((a : ℂ) + lineDirection * (R : ℂ)))) =
        fun θ : ℝ => (m : ℂ) /
          ((a : ℂ) + lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ)) := by
      funext θ
      congr 1
      ring
    rw [← hfun]
    simpa [zTR, zBR, add_comm, add_left_comm, add_assoc] using h
  have hleft : (∫ θ : ℝ in 0..1,
      (m : ℂ) / ((a : ℂ) - lineDirection * (R : ℂ) +
        (m : ℂ) * (θ : ℂ))) = Complex.log zTL - Complex.log zBL := by
    have h := affineLog_integral
      ((a : ℂ) - lineDirection * (R : ℂ)) (m : ℂ) 0 1
      (by
        intro θ hθ
        have hmem := sideLeftLine_mem_slitPlane a R ((m : ℝ) * θ) hR
        simpa [mul_comm, add_comm, add_left_comm, add_assoc] using hmem)
    have hfun : (fun θ : ℝ =>
        (m : ℂ) / ((m : ℂ) * (θ : ℂ) +
          ((a : ℂ) - lineDirection * (R : ℂ)))) =
        fun θ : ℝ => (m : ℂ) /
          ((a : ℂ) - lineDirection * (R : ℂ) + (m : ℂ) * (θ : ℂ)) := by
      funext θ
      congr 1
      ring
    rw [← hfun]
    have htopEndpoint : (a : ℂ) - lineDirection * (R : ℂ) + (m : ℂ) = zTL := by
      dsimp [zTL]
      push_cast
      ring
    have hbottomEndpoint : (a : ℂ) - lineDirection * (R : ℂ) = zBL := rfl
    have h' : (∫ θ : ℝ in 0..1,
        (m : ℂ) / ((m : ℂ) * (θ : ℂ) +
          ((a : ℂ) - lineDirection * (R : ℂ)))) =
        Complex.log ((m : ℂ) + ((a : ℂ) - lineDirection * (R : ℂ))) -
          Complex.log ((a : ℂ) - lineDirection * (R : ℂ)) := by
      simpa using h
    have hlogs : Complex.log ((m : ℂ) + ((a : ℂ) - lineDirection * (R : ℂ))) -
        Complex.log ((a : ℂ) - lineDirection * (R : ℂ)) =
        Complex.log zTL - Complex.log zBL := by
      rw [show (m : ℂ) + ((a : ℂ) - lineDirection * (R : ℂ)) = zTL by
        rw [add_comm]
        exact htopEndpoint,
        hbottomEndpoint]
    exact h'.trans hlogs
  have hztR_im : zTR.im = lineDirection.im * R := by
    dsimp [zTR]
    simp [Complex.add_im, lineDirection_mul_real_im]
  have hztL_im : zTL.im = -(lineDirection.im * R) := by
    dsimp [zTL]
    simp [Complex.sub_im, lineDirection_mul_real_im]
  have hzbR_im : zBR.im = lineDirection.im * R := by
    dsimp [zBR]
    simp [Complex.add_im, lineDirection_mul_real_im]
  have hzbL_im : zBL.im = -(lineDirection.im * R) := by
    dsimp [zBL]
    simp [Complex.sub_im, lineDirection_mul_real_im]
  have hztR : 0 < zTR.im := by rw [hztR_im]; exact mul_pos lineDirection_im_pos hR
  have hztL : zTL.im < 0 := by rw [hztL_im]; exact neg_neg_of_pos (mul_pos lineDirection_im_pos hR)
  have hzbR : 0 < zBR.im := by rw [hzbR_im]; exact mul_pos lineDirection_im_pos hR
  have hzbL : zBL.im < 0 := by rw [hzbL_im]; exact neg_neg_of_pos (mul_pos lineDirection_im_pos hR)
  have hlogBR := log_neg_of_im_pos hzbR
  have hlogBL := log_neg_of_im_neg hzbL
  have htopNeg : (∫ u : ℝ in -R..R,
      -lineDirection / (((a + (m : ℝ) : ℝ) : ℂ) + lineDirection * (u : ℂ))) =
      -(Complex.log zTR - Complex.log zTL) := by
    have hfun : (fun u : ℝ => -lineDirection /
        (((a + (m : ℝ) : ℝ) : ℂ) + lineDirection * (u : ℂ))) =
        fun u : ℝ => -(lineDirection /
          (((a + (m : ℝ) : ℝ) : ℂ) + lineDirection * (u : ℂ))) := by
      funext u
      ring
    rw [hfun, intervalIntegral.integral_neg, htop]
  have hbottomNeg : (∫ u : ℝ in -R..R,
      -lineDirection / ((a : ℂ) + lineDirection * (u : ℂ))) =
      -(Complex.log (-zBR) - Complex.log (-zBL)) := by
    have hfun : (fun u : ℝ => -lineDirection /
        ((a : ℂ) + lineDirection * (u : ℂ))) =
        fun u : ℝ => -(lineDirection / ((a : ℂ) + lineDirection * (u : ℂ))) := by
      funext u
      ring
    rw [hfun, intervalIntegral.integral_neg, hbottom]
  unfold unitPoleBoundary
  rw [htopNeg, hbottomNeg, hright, hleft, hlogBR, hlogBL]
  ring

#print axioms affineLog_integral
#print axioms unitPoleBoundary_eq_neg_two_pi_I

end DirichletHeat.C0.ResidueContour

end
