import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import C0.WeightedGaussianShift
import C0.UniformC0Integral

/-!
# Shifted Gaussian comparison for the cotangent-kernel majorant

This file combines the reciprocal-weight comparison with the finite majorant
`omega` used in the manuscript.  It is a real-variable integral estimate; the
complex contour parametrization is handled separately.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.UniformC0Shift

open MeasureTheory
open DirichletHeat.C0.UniformC0Elementary
open DirichletHeat.C0.WeightedGaussianShift

def gauss (q x : ℝ) : ℝ := Real.exp (-q * x ^ 2)

private theorem shifted_gaussian_integrable (q b : ℝ) (hq : 0 < q) :
    Integrable (fun x : ℝ => gauss q (x + b)) volume := by
  simpa [gauss, add_comm] using
    (integrable_exp_neg_mul_sq hq).comp_add_left b

private theorem gaussian_pair_Ioi_eq (q b : ℝ) (hq : 0 < q) :
    (∫ x in Set.Ioi (0 : ℝ), gauss q (x + b) + gauss q (x - b)) =
      2 * ∫ x in Set.Ioi (0 : ℝ), gauss q x := by
  have hshift := shifted_gaussian_integrable q b hq
  have hshiftMinus := shifted_gaussian_integrable q (-b) hq
  have hshiftMinus' : Integrable (fun x : ℝ => gauss q (x - b)) volume := by
    simpa [sub_eq_add_neg] using hshiftMinus
  have hbase := shifted_gaussian_integrable q 0 hq
  have hsplit : (∫ x in Set.Ioi (0 : ℝ), gauss q (x + b)) +
      (∫ x in Set.Iic (0 : ℝ), gauss q (x + b)) =
      ∫ x, gauss q (x + b) := by
    simpa using integral_add_compl measurableSet_Ioi hshift
  have hreflect : (∫ x in Set.Ioi (0 : ℝ), gauss q (x - b)) =
      ∫ x in Set.Iic (0 : ℝ), gauss q (x + b) := by
    have hraw := integral_comp_neg_Ioi (0 : ℝ)
      (fun x : ℝ => gauss q (x + b))
    have hpoint (x : ℝ) : gauss q (x - b) = gauss q (b - x) := by
      dsimp [gauss]
      congr 1
      ring
    calc
      (∫ x in Set.Ioi (0 : ℝ), gauss q (x - b)) =
          ∫ x in Set.Ioi (0 : ℝ), gauss q (b - x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        exact hpoint x
      _ = ∫ x in Set.Iic (0 : ℝ), gauss q (x + b) := by
        simpa [gauss, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hraw
  have htrans : (∫ x, gauss q (x + b)) = ∫ x, gauss q x := by
    simpa [gauss] using integral_add_right_eq_self (fun x : ℝ => gauss q x) b
  have hsplit0 : (∫ x in Set.Ioi (0 : ℝ), gauss q x) +
      (∫ x in Set.Iic (0 : ℝ), gauss q x) = ∫ x, gauss q x := by
    simpa using integral_add_compl measurableSet_Ioi hbase
  have heven : (∫ x in Set.Iic (0 : ℝ), gauss q x) =
      ∫ x in Set.Ioi (0 : ℝ), gauss q x := by
    symm
    simpa [gauss] using
      (integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => gauss q x))
  calc
    (∫ x in Set.Ioi (0 : ℝ), gauss q (x + b) + gauss q (x - b)) =
        (∫ x in Set.Ioi (0 : ℝ), gauss q (x + b)) +
          ∫ x in Set.Iic (0 : ℝ), gauss q (x + b) := by
      rw [integral_add hshift.integrableOn hshiftMinus'.integrableOn, hreflect]
    _ = ∫ x, gauss q (x + b) := hsplit
    _ = ∫ x, gauss q x := htrans
    _ = (∫ x in Set.Ioi (0 : ℝ), gauss q x) +
          ∫ x in Set.Iic (0 : ℝ), gauss q x := hsplit0.symm
    _ = 2 * ∫ x in Set.Ioi (0 : ℝ), gauss q x := by rw [heven]; ring

private def omegaPair (m : ℕ) (q b x : ℝ) : ℝ :=
  omega m (x / Real.sqrt 2) * (gauss q (x + b) + gauss q (x - b))

def omegaCenter (m : ℕ) (q x : ℝ) : ℝ :=
  omega m (x / Real.sqrt 2) * (2 * gauss q x)

private def omegaPairTerm (m : ℕ) (q b : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) *
    (gauss q (x + b) + gauss q (x - b))

private def omegaCenterTerm (m : ℕ) (q : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) *
    (2 * gauss q x)

private theorem omegaTerm_scaled (j : ℕ) (x : ℝ) :
    omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) =
      Real.sqrt 2 * (1 / max x ((j : ℝ) + 1 / 2)) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hmax : max (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) =
      max x ((j : ℝ) + 1 / 2) / Real.sqrt 2 :=
    max_div_div_right hs.le x ((j : ℝ) + 1 / 2)
  dsimp [omegaTerm]
  rw [hmax]
  have hden : 0 < max x ((j : ℝ) + 1 / 2) := by
    exact (by positivity : 0 < ((j : ℝ) + 1 / 2)).trans_le
      (le_max_right x ((j : ℝ) + 1 / 2))
  field_simp [ne_of_gt hden, ne_of_gt hs]

private theorem omega_pair_integrable (m : ℕ) (hm : 0 < m) (q b : ℝ)
    (hq : 0 < q) :
    Integrable (fun x : ℝ => omegaPair m q b x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let c : ℝ := Real.pi * (m.totient : ℝ) / (m : ℝ)
  have hplus := shifted_gaussian_integrable q b hq
  have hminus := shifted_gaussian_integrable q (-b) hq
  have hminus' : Integrable (fun x : ℝ => gauss q (x - b)) volume := by
    simpa [sub_eq_add_neg] using hminus
  have hpair : Integrable (fun x : ℝ => gauss q (x + b) + gauss q (x - b)) volume :=
    hplus.add hminus'
  have hconst : Integrable (fun x : ℝ => c *
      (gauss q (x + b) + gauss q (x - b)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := hpair.integrableOn.const_mul c
  have hterms : ∀ j ∈ Finset.range m, Integrable
      (fun x : ℝ => omegaPairTerm m q b j x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro j hj
    have hbase := weighted_gaussian_pair_integrable q ((j : ℝ) + 1 / 2) b hq (by positivity)
    have hscaled : (fun x : ℝ => omegaPairTerm m q b j x) =
        fun x => Real.sqrt 2 * ((1 / max x ((j : ℝ) + 1 / 2)) *
          (gauss q (x + b) + gauss q (x - b))) := by
      funext x
      change omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) * _ = _
      rw [omegaTerm_scaled]
      ring
    rw [hscaled]
    exact hbase.const_mul (Real.sqrt 2)
  have hsum : Integrable (fun x : ℝ => ∑ j ∈ Finset.range m,
      omegaPairTerm m q b j x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    apply integrable_finsetSum
    intro j hj
    exact hterms j hj
  have hsplit : (fun x : ℝ => omegaPair m q b x) =
      fun x => c * (gauss q (x + b) + gauss q (x - b)) +
        2 * ∑ j ∈ Finset.range m, omegaPairTerm m q b j x := by
    funext x
    dsimp [omegaPair, omegaPairTerm, c]
    rw [omega, add_mul, mul_assoc, Finset.sum_mul]
  rw [hsplit]
  have hsumScaled : Integrable (fun x : ℝ =>
      2 * ∑ j ∈ Finset.range m, omegaPairTerm m q b j x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := hsum.const_mul 2
  exact hconst.add hsumScaled

private theorem omega_center_integrable (m : ℕ) (hm : 0 < m) (q : ℝ)
    (hq : 0 < q) :
    Integrable (fun x : ℝ => omegaCenter m q x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let c : ℝ := Real.pi * (m.totient : ℝ) / (m : ℝ)
  have hbase := integrable_exp_neg_mul_sq hq
  have hbaseOn : Integrable (fun x : ℝ => gauss q x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := hbase.integrableOn
  have hconstEq : (fun x : ℝ => c * (2 * gauss q x)) =
      fun x => (2 * c) * gauss q x := by
    funext x
    ring
  have hconst : Integrable (fun x : ℝ => c * (2 * gauss q x))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [hconstEq]
    exact hbaseOn.const_mul (2 * c)
  have hterms : ∀ j ∈ Finset.range m, Integrable
      (fun x : ℝ => omegaCenterTerm m q j x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro j hj
    have hbase := weighted_gaussian_center_integrable q ((j : ℝ) + 1 / 2) hq (by positivity)
    have hscaled : (fun x : ℝ => omegaCenterTerm m q j x) =
        fun x => Real.sqrt 2 * ((1 / max x ((j : ℝ) + 1 / 2)) * (2 * gauss q x)) := by
      funext x
      change omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) * _ = _
      rw [omegaTerm_scaled]
      ring
    rw [hscaled]
    exact hbase.const_mul (Real.sqrt 2)
  have hsum : Integrable (fun x : ℝ => ∑ j ∈ Finset.range m,
      omegaCenterTerm m q j x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    apply integrable_finsetSum
    intro j hj
    exact hterms j hj
  have hsplit : (fun x : ℝ => omegaCenter m q x) =
      fun x => c * (2 * gauss q x) +
        2 * ∑ j ∈ Finset.range m, omegaCenterTerm m q j x := by
    funext x
    dsimp [omegaCenter, omegaCenterTerm, c]
    rw [omega, add_mul, mul_assoc, Finset.sum_mul]
  rw [hsplit]
  have hsumScaled : Integrable (fun x : ℝ =>
      2 * ∑ j ∈ Finset.range m, omegaCenterTerm m q j x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := hsum.const_mul 2
  exact hconst.add hsumScaled

private theorem omega_pair_integral_expansion (m : ℕ) (hm : 0 < m) (q b : ℝ)
    (hq : 0 < q) :
    (∫ x in Set.Ioi (0 : ℝ), omegaPair m q b x) =
      (Real.pi * (m.totient : ℝ) / (m : ℝ)) *
          (∫ x in Set.Ioi (0 : ℝ), gauss q (x + b) + gauss q (x - b)) +
        2 * ∑ j ∈ Finset.range m,
          (∫ x in Set.Ioi (0 : ℝ), omegaPairTerm m q b j x) := by
  let c : ℝ := Real.pi * (m.totient : ℝ) / (m : ℝ)
  have hmain := omega_pair_integrable m hm q b hq
  have hpair : Integrable (fun x : ℝ => gauss q (x + b) + gauss q (x - b))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hp : Integrable (fun x : ℝ => gauss q (x + b))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (shifted_gaussian_integrable q b hq).integrableOn
    have hm' : Integrable (fun x : ℝ => gauss q (x + -b))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (shifted_gaussian_integrable q (-b) hq).integrableOn
    have heq : (fun x : ℝ => gauss q (x - b)) =
        fun x => gauss q (x + -b) := by funext x; simp [sub_eq_add_neg]
    convert hp.add hm' using 1
  have hsum : Integrable (fun x : ℝ => ∑ j ∈ Finset.range m,
      omegaPairTerm m q b j x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    apply integrable_finsetSum
    intro j hj
    have h := weighted_gaussian_pair_integrable q ((j : ℝ) + 1 / 2) b hq (by positivity)
    have heq : (fun x : ℝ => omegaPairTerm m q b j x) =
        fun x => Real.sqrt 2 * ((1 / max x ((j : ℝ) + 1 / 2)) *
          (gauss q (x + b) + gauss q (x - b))) := by
      funext x
      change omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) * _ = _
      rw [omegaTerm_scaled]
      ring
    exact (h.const_mul (Real.sqrt 2)).congr
      (Filter.Eventually.of_forall fun x => (congrFun heq x).symm)
  have hsplit : (fun x : ℝ => omegaPair m q b x) =
      fun x => c * (gauss q (x + b) + gauss q (x - b)) +
        2 * ∑ j ∈ Finset.range m, omegaPairTerm m q b j x := by
    funext x
    dsimp [omegaPair, omegaPairTerm, c]
    rw [omega, add_mul, mul_assoc, Finset.sum_mul]
  have hterms : ∀ j ∈ Finset.range m, Integrable
      (fun x : ℝ => omegaPairTerm m q b j x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro j hj
    have h := weighted_gaussian_pair_integrable q ((j : ℝ) + 1 / 2) b hq (by positivity)
    have heq : (fun x : ℝ => omegaPairTerm m q b j x) =
        fun x => Real.sqrt 2 * ((1 / max x ((j : ℝ) + 1 / 2)) *
          (gauss q (x + b) + gauss q (x - b))) := by
      funext x
      change omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) * _ = _
      rw [omegaTerm_scaled]
      ring
    exact (h.const_mul (Real.sqrt 2)).congr
      (Filter.Eventually.of_forall fun x => (congrFun heq x).symm)
  have hsumInt : (∫ x in Set.Ioi (0 : ℝ),
      2 * ∑ j ∈ Finset.range m, omegaPairTerm m q b j x) =
      2 * ∑ j ∈ Finset.range m,
        (∫ x in Set.Ioi (0 : ℝ), omegaPairTerm m q b j x) := by
    calc
      (∫ x in Set.Ioi (0 : ℝ),
          2 * ∑ j ∈ Finset.range m, omegaPairTerm m q b j x) =
          2 * ∫ x in Set.Ioi (0 : ℝ),
            ∑ j ∈ Finset.range m, omegaPairTerm m q b j x := by
        rw [integral_const_mul]
      _ = 2 * ∑ j ∈ Finset.range m,
          (∫ x in Set.Ioi (0 : ℝ), omegaPairTerm m q b j x) := by
        rw [integral_finsetSum (s := Finset.range m) hterms]
  calc
    (∫ x in Set.Ioi (0 : ℝ), omegaPair m q b x) =
        (∫ x in Set.Ioi (0 : ℝ), c * (gauss q (x + b) + gauss q (x - b))) +
          ∫ x in Set.Ioi (0 : ℝ), 2 * ∑ j ∈ Finset.range m,
            omegaPairTerm m q b j x := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun x => congrFun hsplit x)]
      exact integral_add (hpair.const_mul c) (hsum.const_mul 2)
    _ = c * (∫ x in Set.Ioi (0 : ℝ), gauss q (x + b) + gauss q (x - b)) +
          2 * ∑ j ∈ Finset.range m,
            (∫ x in Set.Ioi (0 : ℝ), omegaPairTerm m q b j x) := by
      rw [integral_const_mul, hsumInt]
    _ = _ := by simp [c]

private theorem omega_center_integral_expansion (m : ℕ) (hm : 0 < m) (q : ℝ)
    (hq : 0 < q) :
    (∫ x in Set.Ioi (0 : ℝ), omegaCenter m q x) =
      (Real.pi * (m.totient : ℝ) / (m : ℝ)) *
          (∫ x in Set.Ioi (0 : ℝ), 2 * gauss q x) +
        2 * ∑ j ∈ Finset.range m,
          (∫ x in Set.Ioi (0 : ℝ), omegaCenterTerm m q j x) := by
  let c : ℝ := Real.pi * (m.totient : ℝ) / (m : ℝ)
  have hmain := omega_center_integrable m hm q hq
  have hbase : Integrable (fun x : ℝ => 2 * gauss q x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    exact (integrable_exp_neg_mul_sq hq).integrableOn.const_mul 2
  have hterms : ∀ j ∈ Finset.range m, Integrable
      (fun x : ℝ => omegaCenterTerm m q j x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro j hj
    have h := weighted_gaussian_center_integrable q ((j : ℝ) + 1 / 2) hq (by positivity)
    have heq : (fun x : ℝ => omegaCenterTerm m q j x) =
        fun x => Real.sqrt 2 * ((1 / max x ((j : ℝ) + 1 / 2)) *
          (2 * gauss q x)) := by
      funext x
      change omegaTerm (x / Real.sqrt 2) (((j : ℝ) + 1 / 2) / Real.sqrt 2) * _ = _
      rw [omegaTerm_scaled]
      ring
    exact (h.const_mul (Real.sqrt 2)).congr
      (Filter.Eventually.of_forall fun x => (congrFun heq x).symm)
  have hsum : Integrable (fun x : ℝ => ∑ j ∈ Finset.range m,
      omegaCenterTerm m q j x) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    apply integrable_finsetSum
    intro j hj
    exact hterms j hj
  have hsplit : (fun x : ℝ => omegaCenter m q x) =
      fun x => c * (2 * gauss q x) +
        2 * ∑ j ∈ Finset.range m, omegaCenterTerm m q j x := by
    funext x
    dsimp [omegaCenter, omegaCenterTerm, c]
    rw [omega, add_mul, mul_assoc, Finset.sum_mul]
  have hsumInt : (∫ x in Set.Ioi (0 : ℝ),
      2 * ∑ j ∈ Finset.range m, omegaCenterTerm m q j x) =
      2 * ∑ j ∈ Finset.range m,
        (∫ x in Set.Ioi (0 : ℝ), omegaCenterTerm m q j x) := by
    calc
      (∫ x in Set.Ioi (0 : ℝ),
          2 * ∑ j ∈ Finset.range m, omegaCenterTerm m q j x) =
          2 * ∫ x in Set.Ioi (0 : ℝ),
            ∑ j ∈ Finset.range m, omegaCenterTerm m q j x := by
        rw [integral_const_mul]
      _ = 2 * ∑ j ∈ Finset.range m,
          (∫ x in Set.Ioi (0 : ℝ), omegaCenterTerm m q j x) := by
        rw [integral_finsetSum (s := Finset.range m) hterms]
  calc
    (∫ x in Set.Ioi (0 : ℝ), omegaCenter m q x) =
        (∫ x in Set.Ioi (0 : ℝ), c * (2 * gauss q x)) +
          ∫ x in Set.Ioi (0 : ℝ), 2 * ∑ j ∈ Finset.range m,
            omegaCenterTerm m q j x := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun x => congrFun hsplit x)]
      exact integral_add (hbase.const_mul c) (hsum.const_mul 2)
    _ = c * (∫ x in Set.Ioi (0 : ℝ), 2 * gauss q x) +
          2 * ∑ j ∈ Finset.range m,
            (∫ x in Set.Ioi (0 : ℝ), omegaCenterTerm m q j x) := by
      rw [integral_const_mul, hsumInt]
    _ = _ := by simp [c]

private theorem omega_pair_term_integral_le (m : ℕ) (q b : ℝ) (j : ℕ)
    (hq : 0 < q) (hb : 0 ≤ b) :
    (∫ x in Set.Ioi (0 : ℝ), omegaPairTerm m q b j x) ≤
      (∫ x in Set.Ioi (0 : ℝ), omegaCenterTerm m q j x) := by
  let a : ℝ := (j : ℝ) + 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hbase := reciprocal_weighted_gaussian_pair_Ioi_le q a b hq ha hb
  have hpairEq : (fun x : ℝ => omegaPairTerm m q b j x) =
      fun x => Real.sqrt 2 * ((1 / max x a) *
        (gauss q (x + b) + gauss q (x - b))) := by
    funext x
    dsimp [omegaPairTerm, a]
    rw [omegaTerm_scaled]
    ring
  have hcenterEq : (fun x : ℝ => omegaCenterTerm m q j x) =
      fun x => Real.sqrt 2 * ((1 / max x a) * (2 * gauss q x)) := by
    funext x
    dsimp [omegaCenterTerm, a]
    rw [omegaTerm_scaled]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x => congrFun hpairEq x)]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x => congrFun hcenterEq x)]
  rw [integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbase (Real.sqrt_nonneg 2)

private theorem omega_nonneg (m : ℕ) (y : ℝ) : 0 ≤ omega m y := by
  unfold omega
  have hconst : 0 ≤ Real.pi * (m.totient : ℝ) / (m : ℝ) := by
    apply div_nonneg
    · exact mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)
    · exact Nat.cast_nonneg _
  have hterms : ∀ j ∈ Finset.range m,
      0 ≤ omegaTerm y (((j : ℝ) + 1 / 2) / Real.sqrt 2) := by
    intro j hj
    dsimp [omegaTerm]
    apply one_div_nonneg.mpr
    exact le_of_lt (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  apply add_nonneg hconst
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro j hj
  exact hterms j hj

private theorem omega_shifted_full_integrable (m : ℕ) (q b : ℝ) (hq : 0 < q) :
    Integrable (fun u : ℝ =>
      omega m (|u| / Real.sqrt 2) * gauss q (u + b)) := by
  have hgauss := shifted_gaussian_integrable q b hq
  let C : ℝ := omega m 0
  have hmajor : Integrable (fun u : ℝ => C * gauss q (u + b)) :=
    hgauss.const_mul C
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => omega m (|u| / Real.sqrt 2) * gauss q (u + b)) volume := by
    have hm : Measurable (fun u : ℝ =>
        omega m (|u| / Real.sqrt 2) * gauss q (u + b)) := by
      fun_prop [omega, omegaTerm, gauss]
    exact hm.aestronglyMeasurable
  apply hmajor.mono' hmeas
  filter_upwards with u
  have harg : 0 ≤ |u| / Real.sqrt 2 := by positivity
  have hweight : omega m (|u| / Real.sqrt 2) ≤ C := by
    dsimp [C]
    exact (omega_antitone m) harg
  have hweight0 : 0 ≤ omega m (|u| / Real.sqrt 2) := omega_nonneg m _
  have hgauss0 : 0 ≤ gauss q (u + b) := (Real.exp_pos _).le
  have hleft : 0 ≤ omega m (|u| / Real.sqrt 2) * gauss q (u + b) :=
    mul_nonneg hweight0 hgauss0
  have hright : 0 ≤ C * gauss q (u + b) :=
    mul_nonneg (omega_nonneg m 0) hgauss0
  change ‖omega m (|u| / Real.sqrt 2) * gauss q (u + b)‖ ≤
      C * gauss q (u + b)
  rw [Real.norm_eq_abs, abs_of_nonneg hleft]
  exact mul_le_mul_of_nonneg_right hweight hgauss0

/-- Integrability of the shifted Gaussian against the finite cotangent
majorant on the whole real line. -/
theorem omega_shifted_gaussian_integrable (m : ℕ) (q b : ℝ) (hq : 0 < q) :
    Integrable (fun u : ℝ =>
      omega m (|u| / Real.sqrt 2) * gauss q (u + b)) :=
  omega_shifted_full_integrable m q b hq

private theorem omega_shifted_full_eq_pair (m : ℕ) (hm : 0 < m)
    (q b : ℝ) (hq : 0 < q) :
    (∫ u : ℝ, omega m (|u| / Real.sqrt 2) * gauss q (u + b)) =
      (∫ x in Set.Ioi (0 : ℝ), omegaPair m q b x) := by
  have hwhole := omega_shifted_full_integrable m q b hq
  have hsplit : (∫ u : ℝ,
      omega m (|u| / Real.sqrt 2) * gauss q (u + b)) =
      (∫ x in Set.Ioi (0 : ℝ),
        omega m (|x| / Real.sqrt 2) * gauss q (x + b)) +
      (∫ x in Set.Iic (0 : ℝ),
        omega m (|x| / Real.sqrt 2) * gauss q (x + b)) := by
    have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hwhole
    have hcomp : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := by
      ext x
      simp
    rw [hcomp] at h
    exact h.symm
  have hneg : (∫ x in Set.Iic (0 : ℝ),
      omega m (|x| / Real.sqrt 2) * gauss q (x + b)) =
      (∫ x in Set.Ioi (0 : ℝ),
        omega m (x / Real.sqrt 2) * gauss q (x - b)) := by
    have hraw := integral_comp_neg_Ioi (0 : ℝ)
      (fun x : ℝ => omega m (|x| / Real.sqrt 2) * gauss q (x + b))
    calc
      (∫ x in Set.Iic (0 : ℝ),
          omega m (|x| / Real.sqrt 2) * gauss q (x + b)) =
        ∫ x in Set.Ioi (0 : ℝ),
          omega m (|-x| / Real.sqrt 2) * gauss q (-x + b) := by
        simpa using hraw.symm
      _ = ∫ x in Set.Ioi (0 : ℝ),
          omega m (x / Real.sqrt 2) * gauss q (x - b) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hx0 : 0 < x := hx
        dsimp
        rw [abs_neg, abs_of_pos hx0]
        dsimp [gauss]
        congr 1
        ring
  have hpos : (∫ x in Set.Ioi (0 : ℝ),
      omega m (|x| / Real.sqrt 2) * gauss q (x + b)) =
      (∫ x in Set.Ioi (0 : ℝ),
        omega m (x / Real.sqrt 2) * gauss q (x + b)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := by simpa using hx
    dsimp
    rw [abs_of_pos hx0]
  rw [hsplit, hneg, hpos]
  let f : ℝ → ℝ := fun x => omega m (x / Real.sqrt 2) * gauss q (x + b)
  let g : ℝ → ℝ := fun x => omega m (x / Real.sqrt 2) * gauss q (x - b)
  have hf : Integrable f (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h : Integrable (fun x : ℝ =>
        omega m (|x| / Real.sqrt 2) * gauss q (x + b))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (omega_shifted_full_integrable m q b hq).integrableOn
    apply h.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    dsimp [f]
    rw [abs_of_nonneg (le_of_lt hx)]
  have hg : Integrable g (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h : Integrable (fun x : ℝ =>
        omega m (|x| / Real.sqrt 2) * gauss q (x - b))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hh : Integrable (fun x : ℝ =>
          omega m (|x| / Real.sqrt 2) * gauss q (x + -b))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (omega_shifted_full_integrable m q (-b) hq).integrableOn
      convert hh using 1
    apply h.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    dsimp [g]
    rw [abs_of_nonneg (le_of_lt hx), sub_eq_add_neg]
  calc
    (∫ x in Set.Ioi (0 : ℝ), f x) + ∫ x in Set.Ioi (0 : ℝ), g x =
        ∫ x in Set.Ioi (0 : ℝ), f x + g x := by rw [integral_add hf hg]
    _ = ∫ x in Set.Ioi (0 : ℝ), omegaPair m q b x := by
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      dsimp [omegaPair, f, g]
      ring

theorem omega_center_full_eq_halfline (m : ℕ) (hm : 0 < m)
    (q : ℝ) (hq : 0 < q) :
    (∫ u : ℝ, omega m (|u| / Real.sqrt 2) * gauss q u) =
      (∫ x in Set.Ioi (0 : ℝ), omegaCenter m q x) := by
  have hwhole := omega_shifted_full_integrable m q 0 hq
  have hsplit : (∫ u : ℝ,
      omega m (|u| / Real.sqrt 2) * gauss q u) =
      (∫ x in Set.Ioi (0 : ℝ), omega m (|x| / Real.sqrt 2) * gauss q x) +
      (∫ x in Set.Iic (0 : ℝ), omega m (|x| / Real.sqrt 2) * gauss q x) := by
    have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hwhole
    have hcomp : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := by
      ext x
      simp
    rw [hcomp] at h
    simpa [add_zero] using h.symm
  have hneg : (∫ x in Set.Iic (0 : ℝ),
      omega m (|x| / Real.sqrt 2) * gauss q x) =
      (∫ x in Set.Ioi (0 : ℝ),
        omega m (x / Real.sqrt 2) * gauss q x) := by
    have hraw := integral_comp_neg_Ioi (0 : ℝ)
      (fun x : ℝ => omega m (|x| / Real.sqrt 2) * gauss q x)
    calc
      _ = ∫ x in Set.Ioi (0 : ℝ),
          omega m (|-x| / Real.sqrt 2) * gauss q (-x) := by simpa using hraw.symm
      _ = ∫ x in Set.Ioi (0 : ℝ),
          omega m (x / Real.sqrt 2) * gauss q x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hx0 : 0 < x := by simpa using hx
        dsimp
        rw [abs_neg, abs_of_pos hx0]
        dsimp [gauss]
        congr 1
        apply congrArg Real.exp
        ring_nf
  have hpos : (∫ x in Set.Ioi (0 : ℝ),
      omega m (|x| / Real.sqrt 2) * gauss q x) =
      (∫ x in Set.Ioi (0 : ℝ),
        omega m (x / Real.sqrt 2) * gauss q x) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := by simpa using hx
    dsimp
    rw [abs_of_pos hx0]
  rw [hsplit, hneg, hpos]
  calc
    (∫ x in Set.Ioi (0 : ℝ), omega m (x / Real.sqrt 2) * gauss q x) +
        ∫ x in Set.Ioi (0 : ℝ), omega m (x / Real.sqrt 2) * gauss q x =
      2 * ∫ x in Set.Ioi (0 : ℝ), omega m (x / Real.sqrt 2) * gauss q x := by ring
    _ = ∫ x in Set.Ioi (0 : ℝ), omegaCenter m q x := by
      symm
      calc
        (∫ x in Set.Ioi (0 : ℝ), omegaCenter m q x) =
            ∫ x in Set.Ioi (0 : ℝ),
              2 * (omega m (x / Real.sqrt 2) * gauss q x) := by
          apply integral_congr_ae
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
          dsimp [omegaCenter]
          ring
        _ = 2 * ∫ x in Set.Ioi (0 : ℝ),
              omega m (x / Real.sqrt 2) * gauss q x := by rw [integral_const_mul]

/-- The finite majorant's Gaussian convolution is maximal when the Gaussian
is centered. This is the integral comparison needed after taking absolute
values on a shifted midpoint contour. -/
theorem omega_shifted_gaussian_Ioi_le (m : ℕ) (hm : 0 < m) (q b : ℝ)
    (hq : 0 < q) (hb : 0 ≤ b) :
    (∫ x in Set.Ioi (0 : ℝ), omegaPair m q b x) ≤
      (∫ x in Set.Ioi (0 : ℝ), omegaCenter m q x) := by
  rw [omega_pair_integral_expansion m hm q b hq,
    omega_center_integral_expansion m hm q hq]
  rw [gaussian_pair_Ioi_eq q b hq]
  rw [integral_const_mul]
  have hsum : (∑ j ∈ Finset.range m,
      (∫ x in Set.Ioi (0 : ℝ), omegaPairTerm m q b j x)) ≤
      ∑ j ∈ Finset.range m,
        (∫ x in Set.Ioi (0 : ℝ), omegaCenterTerm m q j x) := by
    apply Finset.sum_le_sum
    intro j hj
    exact omega_pair_term_integral_le m q b j hq hb
  have htwo : 0 ≤ (2 : ℝ) := by norm_num
  have hc : 0 ≤ Real.pi * (m.totient : ℝ) / (m : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum htwo, hc]

/-- On the whole real line, shifting the Gaussian away from the center cannot
increase its integral against the even finite majorant `omega`. -/
theorem omega_shifted_gaussian_full_le_centered (m : ℕ) (hm : 0 < m)
    (q b : ℝ) (hq : 0 < q) :
    (∫ u : ℝ, omega m (|u| / Real.sqrt 2) * gauss q (u + b)) ≤
      (∫ u : ℝ, omega m (|u| / Real.sqrt 2) * gauss q u) := by
  rw [omega_shifted_full_eq_pair m hm q b hq,
    omega_center_full_eq_halfline m hm q hq]
  by_cases hb : 0 ≤ b
  · exact omega_shifted_gaussian_Ioi_le m hm q b hq hb
  · have habs : |b| = -b := abs_of_neg (lt_of_not_ge hb)
    have hpair : ∀ x : ℝ, omegaPair m q b x = omegaPair m q |b| x := by
      intro x
      dsimp [omegaPair, gauss]
      rw [habs]
      ring
    rw [show (∫ x in Set.Ioi (0 : ℝ), omegaPair m q b x) =
      ∫ x in Set.Ioi (0 : ℝ), omegaPair m q |b| x by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        exact hpair x]
    exact omega_shifted_gaussian_Ioi_le m hm q |b| hq (abs_nonneg b)

end DirichletHeat.C0.UniformC0Shift
