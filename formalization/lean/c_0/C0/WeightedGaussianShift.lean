import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import C0.CenteredIntervalConvolution

/-!
# A decreasing weight preserves the centered-Gaussian comparison

The contour estimate has a reciprocal-distance weight.  This file proves a
finite-interval form of the needed shifted-Gaussian inequality by combining
the centered interval lemma with the second mean value theorem for interval
integrals.  No convolution inequality is used as an assumption.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.WeightedGaussianShift

open MeasureTheory

private def gauss (q x : ℝ) : ℝ := Real.exp (-q * x ^ 2)

/-- The two half-line pieces of a translated even Gaussian have no more mass
on a centered interval than twice the centered Gaussian. -/
theorem gaussian_pair_interval_le (q r b : ℝ) (hq : 0 < q)
    (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (∫ x in 0..r, gauss q (x + b) + gauss q (x - b)) ≤
      2 * ∫ x in 0..r, gauss q x := by
  have hshift : (∫ x in -r..r, gauss q (x + b)) ≤
      ∫ x in -r..r, gauss q x := by
    simpa [gauss] using
      DirichletHeat.C0.CenteredIntervalConvolution.gaussian_interval_shift_le
        q r b hq hr hb
  have hcont : Continuous (gauss q) := by fun_prop [gauss]
  have hcontPlus : Continuous (fun x : ℝ => gauss q (x + b)) :=
    hcont.comp (continuous_id.add continuous_const)
  have hcontMinus : Continuous (fun x : ℝ => gauss q (x - b)) :=
    hcont.comp (continuous_id.sub continuous_const)
  have hIleft : IntervalIntegrable (fun x : ℝ => gauss q (x + b)) volume (-r) 0 :=
    hcontPlus.intervalIntegrable _ _
  have hIright : IntervalIntegrable (fun x : ℝ => gauss q (x + b)) volume 0 r :=
    hcontPlus.intervalIntegrable _ _
  have hIcenterLeft : IntervalIntegrable (gauss q) volume (-r) 0 :=
    hcont.intervalIntegrable _ _
  have hIcenterRight : IntervalIntegrable (gauss q) volume 0 r :=
    hcont.intervalIntegrable _ _
  have hleft : (∫ x in -r..r, gauss q (x + b)) =
      ∫ x in 0..r, gauss q (x + b) + gauss q (x - b) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hIleft hIright]
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => gauss q (x + b)) (a := (0 : ℝ)) (b := r)
    have hneg' : (∫ x in -r..0, gauss q (x + b)) =
        ∫ x in 0..r, gauss q (-x + b) := by simpa using hneg.symm
    have heven : ∀ x : ℝ, gauss q (-x + b) = gauss q (x - b) := by
      intro x
      change Real.exp (-q * (-x + b) ^ 2) = Real.exp (-q * (x - b) ^ 2)
      congr 1
      ring
    rw [hneg']
    have hIneg : IntervalIntegrable (fun x : ℝ => gauss q (-x + b)) volume 0 r := by
      have hc : Continuous (fun x : ℝ => gauss q (-x + b)) := by fun_prop [gauss]
      exact hc.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hIneg hIright]
    rw [intervalIntegral.integral_congr (fun x _ => by rw [heven, add_comm])]
  have hcenter : (∫ x in -r..r, gauss q x) =
      2 * ∫ x in 0..r, gauss q x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hIcenterLeft hIcenterRight]
    have hneg := intervalIntegral.integral_comp_neg
      (f := gauss q) (a := (0 : ℝ)) (b := r)
    have hneg' : (∫ x in -r..0, gauss q x) = ∫ x in 0..r, gauss q (-x) := by
      simpa using hneg.symm
    have heven : ∀ x : ℝ, gauss q (-x) = gauss q x := by
      intro x
      change Real.exp (-q * (-x) ^ 2) = Real.exp (-q * x ^ 2)
      congr 1
      ring
    rw [hneg']
    rw [intervalIntegral.integral_congr (fun x _ => heven x)]
    ring
  calc
    (∫ x in 0..r, gauss q (x + b) + gauss q (x - b)) =
        ∫ x in -r..r, gauss q (x + b) := hleft.symm
    _ ≤ ∫ x in -r..r, gauss q x := hshift
    _ = 2 * ∫ x in 0..r, gauss q x := hcenter

/-- On every finite interval, multiplying by a nonnegative antitone
reciprocal-distance weight preserves the centered-Gaussian comparison. -/
theorem reciprocal_weighted_gaussian_pair_interval_le
    (q a b R : ℝ) (hq : 0 < q) (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 ≤ R) :
    (∫ x in 0..R,
      (1 / max x a) * (gauss q (x + b) + gauss q (x - b))) ≤
      (∫ x in 0..R, (1 / max x a) * (2 * gauss q x)) := by
  let w : ℝ → ℝ := fun x => 1 / max x a
  let h : ℝ → ℝ := fun x => gauss q (x + b) + gauss q (x - b) - 2 * gauss q x
  have hwNonneg : 0 ≤ w R := by
    dsimp [w]
    positivity
  have hwAnti : AntitoneOn w (Set.Icc (0 : ℝ) R) := by
    intro x hx y hy hxy
    dsimp [w]
    apply one_div_le_one_div_of_le
    · exact lt_of_lt_of_le ha (le_max_right x a)
    · exact max_le_max hxy le_rfl
  have hhInt : IntervalIntegrable h volume 0 R := by
    have hcont : Continuous h := by
      dsimp [h]
      fun_prop [gauss]
    exact hcont.intervalIntegrable 0 R
  obtain ⟨ξ, hξ, hmv⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    (a := (0 : ℝ)) (b := R) hR hwNonneg hwAnti hhInt
  have hcum := gaussian_pair_interval_le q ξ b hq hξ.1 hb
  have hcum' : (∫ x in 0..ξ, h x) ≤ 0 := by
    have hcont : Continuous (gauss q) := by fun_prop [gauss]
    have hcontPlus : Continuous (fun x : ℝ => gauss q (x + b)) :=
      hcont.comp (continuous_id.add continuous_const)
    have hcontMinus : Continuous (fun x : ℝ => gauss q (x - b)) :=
      hcont.comp (continuous_id.sub continuous_const)
    have hIplus : IntervalIntegrable (fun x : ℝ => gauss q (x + b)) volume 0 ξ :=
      hcontPlus.intervalIntegrable _ _
    have hIminus : IntervalIntegrable (fun x : ℝ => gauss q (x - b)) volume 0 ξ :=
      hcontMinus.intervalIntegrable _ _
    have hIbase : IntervalIntegrable (gauss q) volume 0 ξ :=
      hcont.intervalIntegrable _ _
    have hscale : (∫ x in 0..ξ, 2 * gauss q x) =
        2 * ∫ x in 0..ξ, gauss q x := by
      rw [intervalIntegral.integral_const_mul]
    have heq : (∫ x in 0..ξ, h x) =
        (∫ x in 0..ξ, gauss q (x + b) + gauss q (x - b)) -
          (∫ x in 0..ξ, 2 * gauss q x) := by
      dsimp [h]
      rw [intervalIntegral.integral_sub (hIplus.add hIminus) (hIbase.const_mul 2)]
    rw [heq, hscale]
    linarith
  have hweighted : (∫ x in 0..R, w x * h x) ≤ 0 := by
    rw [hmv]
    have hw0 : 0 ≤ w 0 := by dsimp [w]; positivity
    exact mul_nonpos_of_nonneg_of_nonpos hw0 hcum'
  have hrewrite : (fun x : ℝ => w x * h x) =
      fun x => w x * (gauss q (x + b) + gauss q (x - b)) -
        w x * (2 * gauss q x) := by
    funext x
    dsimp [h]
    ring
  have hcontFirst : Continuous (fun x : ℝ => w x *
      (gauss q (x + b) + gauss q (x - b))) := by
    have hwcont : Continuous w := by
      dsimp [w]
      exact continuous_const.div₀ (continuous_id.max continuous_const)
        (fun x => ne_of_gt (lt_of_lt_of_le ha (le_max_right x a)))
    have hplus : Continuous (fun x : ℝ => gauss q (x + b)) := by fun_prop [gauss]
    have hminus : Continuous (fun x : ℝ => gauss q (x - b)) := by fun_prop [gauss]
    exact hwcont.mul (hplus.add hminus)
  have hcontSecond : Continuous (fun x : ℝ => w x * (2 * gauss q x)) := by
    have hwcont : Continuous w := by
      dsimp [w]
      exact continuous_const.div₀ (continuous_id.max continuous_const)
        (fun x => ne_of_gt (lt_of_lt_of_le ha (le_max_right x a)))
    exact hwcont.mul (continuous_const.mul (by fun_prop [gauss]))
  have hI1 : IntervalIntegrable
      (fun x : ℝ => w x * (gauss q (x + b) + gauss q (x - b))) volume 0 R :=
    hcontFirst.intervalIntegrable _ _
  have hI2 : IntervalIntegrable
      (fun x : ℝ => w x * (2 * gauss q x)) volume 0 R :=
    hcontSecond.intervalIntegrable _ _
  have hdiff :
      (∫ x in 0..R, w x * (gauss q (x + b) + gauss q (x - b))) -
        (∫ x in 0..R, w x * (2 * gauss q x)) =
      ∫ x in 0..R, w x * h x := by
    rw [← intervalIntegral.integral_sub hI1 hI2]
    exact intervalIntegral.integral_congr (fun x _ => (congrFun hrewrite x).symm)
  have hleDiff :
      (∫ x in 0..R, w x * (gauss q (x + b) + gauss q (x - b))) -
        (∫ x in 0..R, w x * (2 * gauss q x)) ≤ 0 := by
    rw [hdiff]
    exact hweighted
  exact sub_nonpos.mp hleDiff

/-- A reciprocal weight times any translate of a Gaussian is integrable on
the positive half-line. -/
theorem weighted_gaussian_shift_integrable (q a c : ℝ)
    (hq : 0 < q) (ha : 0 < a) :
    Integrable (fun x : ℝ => (1 / max x a) * gauss q (x + c))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hcoef : 0 < q / 2 := by positivity
  have hbase : Integrable (fun x : ℝ => gauss (q / 2) x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    change IntegrableOn (fun x : ℝ => Real.exp (-(q / 2) * x ^ 2)) (Set.Ioi 0)
    exact integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hcoef
  let C : ℝ := (1 / a) * Real.exp (q * c ^ 2)
  have hmajor : Integrable (fun x : ℝ => C * gauss (q / 2) x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := hbase.const_mul C
  have hsource : AEStronglyMeasurable
      (fun x : ℝ => (1 / max x a) * gauss q (x + c))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    apply Measurable.aestronglyMeasurable
    fun_prop [gauss]
  apply hmajor.mono' hsource
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x _
  have hweight : 0 ≤ 1 / max x a := by
    positivity
  have hweight_le : 1 / max x a ≤ 1 / a :=
    one_div_le_one_div_of_le ha (le_max_right x a)
  have hexp : -q * (x + c) ^ 2 ≤ -(q / 2) * x ^ 2 + q * c ^ 2 := by
    nlinarith [mul_nonneg hq.le (sq_nonneg (x + 2 * c))]
  have hshift : gauss q (x + c) ≤ Real.exp (q * c ^ 2) * gauss (q / 2) x := by
    calc
      gauss q (x + c) = Real.exp (-q * (x + c) ^ 2) := rfl
      _ ≤ Real.exp (-(q / 2) * x ^ 2 + q * c ^ 2) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (q * c ^ 2) * Real.exp (-(q / 2) * x ^ 2) := by
        rw [Real.exp_add]
        exact mul_comm _ _
      _ = Real.exp (q * c ^ 2) * gauss (q / 2) x := by rw [gauss]
  have hgauss_nonneg : 0 ≤ gauss (q / 2) x := (Real.exp_pos _).le
  have hleft_nonneg : 0 ≤ (1 / max x a) * gauss q (x + c) :=
    mul_nonneg hweight (Real.exp_pos _).le
  have hbound : (1 / max x a) * gauss q (x + c) ≤ C * gauss (q / 2) x := by
    dsimp [C]
    calc
      (1 / max x a) * gauss q (x + c) ≤
          (1 / a) * (Real.exp (q * c ^ 2) * gauss (q / 2) x) :=
        mul_le_mul hweight_le hshift (Real.exp_pos _).le (by positivity)
      _ = (1 / a * Real.exp (q * c ^ 2)) * gauss (q / 2) x := by
        exact (mul_assoc _ _ _).symm
  change ‖(1 / max x a) * gauss q (x + c)‖ ≤ C * gauss (q / 2) x
  rw [Real.norm_eq_abs, abs_of_nonneg hleft_nonneg]
  exact hbound

/-- Integrability of the reciprocal-weighted pair of shifted Gaussians. -/
theorem weighted_gaussian_pair_integrable (q a b : ℝ)
    (hq : 0 < q) (ha : 0 < a) :
    Integrable
      (fun x : ℝ => (1 / max x a) * (gauss q (x + b) + gauss q (x - b)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hp := weighted_gaussian_shift_integrable q a b hq ha
  have hm := weighted_gaussian_shift_integrable q a (-b) hq ha
  have heq : (fun x : ℝ => (1 / max x a) *
      (gauss q (x + b) + gauss q (x - b))) =
      fun x => (1 / max x a) * gauss q (x + b) +
        (1 / max x a) * gauss q (x + -b) := by
    funext x
    ring
  rw [heq]
  exact hp.add hm

/-- Integrability of the reciprocal-weighted centered Gaussian. -/
theorem weighted_gaussian_center_integrable (q a : ℝ)
    (hq : 0 < q) (ha : 0 < a) :
    Integrable (fun x : ℝ => (1 / max x a) * (2 * gauss q x))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hbase := weighted_gaussian_shift_integrable q a 0 hq ha
  have heq : (fun x : ℝ => (1 / max x a) * (2 * gauss q x)) =
      fun x => 2 * ((1 / max x a) * gauss q (x + 0)) := by
    funext x
    ring
  rw [heq]
  exact hbase.const_mul 2

/-- The reciprocal-weighted shifted Gaussian comparison on the whole
positive half-line. It follows from the finite-interval inequality by taking
the improper-integral limit; integrability is proved here rather than assumed. -/
theorem reciprocal_weighted_gaussian_pair_Ioi_le
    (q a b : ℝ) (hq : 0 < q) (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ x in Set.Ioi (0 : ℝ),
      (1 / max x a) * (gauss q (x + b) + gauss q (x - b))) ≤
      (∫ x in Set.Ioi (0 : ℝ), (1 / max x a) * (2 * gauss q x)) := by
  have hleftInt := weighted_gaussian_pair_integrable q a b hq ha
  have hrightInt := weighted_gaussian_center_integrable q a hq ha
  have hleftLim := intervalIntegral_tendsto_integral_Ioi (μ := volume) (f :=
      fun x : ℝ => (1 / max x a) * (gauss q (x + b) + gauss q (x - b)))
    0 hleftInt Filter.tendsto_id
  have hrightLim := intervalIntegral_tendsto_integral_Ioi (μ := volume) (f :=
      fun x : ℝ => (1 / max x a) * (2 * gauss q x)) 0 hrightInt Filter.tendsto_id
  have hdiffLim := hleftLim.sub hrightLim
  have hfinite : ∀ᶠ R : ℝ in Filter.atTop,
      (∫ x in 0..R, (1 / max x a) *
        (gauss q (x + b) + gauss q (x - b))) -
      (∫ x in 0..R, (1 / max x a) * (2 * gauss q x)) ≤ 0 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    exact sub_nonpos.mpr
      (reciprocal_weighted_gaussian_pair_interval_le q a b R hq ha hb hR)
  have hlim :
      (∫ x in Set.Ioi (0 : ℝ),
        (1 / max x a) * (gauss q (x + b) + gauss q (x - b))) -
      (∫ x in Set.Ioi (0 : ℝ), (1 / max x a) * (2 * gauss q x)) ≤ 0 := by
    exact le_of_tendsto hdiffLim hfinite
  exact sub_nonpos.mp hlim

end DirichletHeat.C0.WeightedGaussianShift
