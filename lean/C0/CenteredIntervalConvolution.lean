import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A centered interval captures the most mass of an even decreasing function

If a continuous function is even and decreases on the nonnegative axis, then
its integral over a fixed-length interval is largest when that interval is
centered at zero. This is the interval-mass ingredient for the Gaussian
convolution estimate in the uniform bound for `C₀`.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.CenteredIntervalConvolution

open MeasureTheory

/-- For a continuous even function decreasing on `[0,∞)`, translating a
centered interval to the right cannot increase its integral. -/
theorem integral_shifted_centered_interval_le
    (f : ℝ → ℝ) (hf : Continuous f)
    (heven : ∀ x, f (-x) = f x)
    (hanti : AntitoneOn f (Set.Ici (0 : ℝ)))
    (r b : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (∫ x in -r..r, f (x + b)) ≤ ∫ x in -r..r, f x := by
  let F : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, f y
  let G : ℝ → ℝ := (fun x => F (x + r)) - fun x => F (x - r)
  have hFderiv (x : ℝ) : HasDerivAt F (f x) x := by
    dsimp [F]
    exact intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 x)
      (hf.stronglyMeasurableAtFilter volume (nhds x))
      hf.continuousAt
  have hGderiv (x : ℝ) : HasDerivAt G (f (x + r) - f (x - r)) x := by
    have hp := (hFderiv (x + r)).comp x ((hasDerivAt_id x).add_const r)
    have hm := (hFderiv (x - r)).comp x ((hasDerivAt_id x).sub_const r)
    simpa only [G, Function.comp_def, id_eq, mul_one] using hp.sub hm
  have hGcont : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hGderiv x).continuousAt
  have hGdiff : Differentiable ℝ G := by
    intro x
    exact (hGderiv x).differentiableAt
  have hGantitone (B : ℝ) (hB : 0 ≤ B) :
      AntitoneOn G (Set.Icc (0 : ℝ) B) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      hGcont.continuousOn hGdiff.differentiableOn
    intro x hx
    have hx0 : 0 ≤ x := by
      rw [interior_Icc, Set.mem_Ioo] at hx
      exact le_of_lt hx.1
    have hxabs : |x - r| ≤ x + r := by
      rw [abs_le]
      constructor <;> linarith
    have harg : |x - r| ∈ Set.Ici (0 : ℝ) := by
      exact Set.mem_Ici.mpr (abs_nonneg _)
    have htop : x + r ∈ Set.Ici (0 : ℝ) := by
      exact Set.mem_Ici.mpr (add_nonneg hx0 hr)
    have hmono := hanti harg htop hxabs
    have habs (y : ℝ) : f |y| = f y := by
      by_cases hy : 0 ≤ y
      · rw [abs_of_nonneg hy]
      · rw [abs_of_neg (lt_of_not_ge hy)]
        exact heven y
    have hder := (hGderiv x).deriv
    rw [hder]
    rw [habs (x - r)] at hmono
    exact sub_nonpos.mpr hmono
  have hshifted : (∫ x in -r..r, f (x + b)) = G b := by
    rw [intervalIntegral.integral_comp_add_right]
    have hleft : -r + b = b - r := by ring
    have hright : r + b = b + r := by ring
    rw [hleft, hright]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hFderiv x) (hf.intervalIntegrable (b - r) (b + r))
    simpa [F, G] using hFTC
  have hcentered : (∫ x in -r..r, f x) = G 0 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hFderiv x) (hf.intervalIntegrable (-r) r)
    have h := hFTC
    simpa [F, G] using h
  rw [hshifted, hcentered]
  exact hGantitone b hb (by simp [hb]) (by simp [hb]) hb

end DirichletHeat.C0.CenteredIntervalConvolution

namespace DirichletHeat.C0.CenteredIntervalConvolution

/-- A centered interval captures at least as much of a translated Gaussian
as the same interval shifted away from the origin. -/
theorem gaussian_interval_shift_le (q r b : ℝ) (hq : 0 < q)
    (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (∫ x in -r..r, Real.exp (-q * (x + b) ^ 2)) ≤
      ∫ x in -r..r, Real.exp (-q * x ^ 2) := by
  let f : ℝ → ℝ := fun x => Real.exp (-q * x ^ 2)
  have hf : Continuous f := by fun_prop
  have heven : ∀ x, f (-x) = f x := by
    intro x
    simp [f]
  have hanti : AntitoneOn f (Set.Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    have hsq : x ^ 2 ≤ y ^ 2 := by
      have hx0 : 0 ≤ x := hx
      have hy0 : 0 ≤ y := hy
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx0 hy0)]
    change Real.exp (-q * y ^ 2) ≤ Real.exp (-q * x ^ 2)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hq.le]
  simpa [f] using
    integral_shifted_centered_interval_le f hf heven hanti r b hr hb

end DirichletHeat.C0.CenteredIntervalConvolution

