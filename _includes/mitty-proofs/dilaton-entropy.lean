import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Specific heat at fixed charge for the electric dilaton family
Lu and Lü, arXiv:2507.17812v1, (33)–(35) and Appendix B (88).
Here p = N/4 and v = q/(μ+q). The logarithmic slope is S U/T.
-/
noncomputable section
namespace Dilaton
open Set

def tau (p v : ℝ) := (1-v)^p
def L (p v : ℝ) := 1+(1-2*p)*v
def slope (p v : ℝ) := p*v/L p v - 1/2
def B (p v : ℝ) := tau p v * slope p v

private theorem posL {p v : ℝ} (hp : p ≤ 1) (hv : 0 ≤ v) (hv' : v < 1) :
    0 < L p v := by
  unfold L
  nlinarith

/-- Compare derivatives using Bernoulli with exponent 1-p. -/
theorem quadratic {p v : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hv : 0 ≤ v) (hv' : v < 1) :
    tau p v ≤ 1-p*v-p*(1-p)*v^2/2 := by
  let f := fun t : ℝ => 1-p*t-p*(1-p)*t^2/2 - (1-t)^p
  have hd (t : ℝ) (ht : t < 1) :
      HasDerivAt f (p*((1-t)^(p-1)-(1+(1-p)*t))) t := by
    have h := hasDerivAt_id' t
    have hr := (h.const_sub 1).rpow_const (p := p) (Or.inl (sub_pos.mpr ht).ne')
    apply ((((h.const_mul p).const_sub 1).sub
      (((h.fun_pow 2).const_mul (p*(1-p))).div_const 2)).sub hr).congr_deriv
    norm_num
    ring
  have hm : MonotoneOn f (Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t (ht.2.trans_lt hv')).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hd t (ht.2.trans hv')).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    have ht' := ht.2.trans hv'
    have h0 := ht.1
    have ht1 := sub_pos.mpr ht'
    have h1 : 0 ≤ 1-p := by linarith
    have h2 := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ -t by linarith) h1 (by linarith)
    rw [← sub_eq_add_neg] at h2
    rw [(hd t ht').deriv]
    apply mul_nonneg hp.le
    rw [sub_nonneg, show p-1 = -(1-p) by ring, Real.rpow_neg ht1.le,
      ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos ht1 _)]
    apply le_trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    nlinarith [sq_nonneg ((1-p)*t)]
  have h := hm (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv
  simp [f] at h
  unfold tau
  linarith

/-- The refined gap, the lower slope bound and both equality cases. -/
theorem refined {p v : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hv : 0 ≤ v) (hv' : v < 1) :
    -1/2 ≤ slope p v ∧ (slope p v = -1/2 ↔ v = 0) ∧
    p*(1-p)*v^2*(3+(1-p)*v)/(2*L p v) ≤ 1-B p v-3/2*tau p v ∧
    B p v + 3/2*tau p v ≤ 1 ∧ (B p v + 3/2*tau p v = 1 ↔ v = 0 ∨ p = 1) := by
  have hl := posL hp' hv hv'
  have h1 : 0 ≤ 1-p := by linarith
  have he : L p v * (1-B p v-3/2*tau p v) =
      L p v - (1+(1-p)*v)*tau p v := by
    unfold B slope
    field_simp
    unfold L
    ring
  have hg : p*(1-p)*v^2*(3+(1-p)*v)/(2*L p v) ≤ 1-B p v-3/2*tau p v := by
    rw [div_le_iff₀ (by positivity)]
    have ht := mul_le_mul_of_nonneg_left (quadratic hp hp' hv hv')
      (show 0 ≤ 1+(1-p)*v by positivity)
    unfold L at he ⊢
    linarith
  have hle : B p v + 3/2*tau p v ≤ 1 := by
    have hnn : 0 ≤ p*(1-p)*v^2*(3+(1-p)*v)/(2*L p v) := by positivity
    linarith
  refine ⟨?_, ?_, hg, hle, ?_⟩
  · unfold slope
    linarith [show 0 ≤ p*v/L p v by positivity]
  · unfold slope
    constructor
    · intro h
      have hz : p*v/L p v = 0 := by linarith
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hl.ne')).resolve_left hp.ne'
    · rintro rfl
      ring
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    have hv0 := lt_of_le_of_ne hv (Ne.symm hne.1)
    have hp1 := sub_pos.mpr (lt_of_le_of_ne hp' hne.2)
    have : 0 < p*(1-p)*v^2*(3+(1-p)*v)/(2*L p v) := by positivity
    linarith
  · rintro (rfl|rfl)
    · norm_num [B, slope, tau]
    · have ht : tau 1 v = 1-v := by simp [tau]
      have hz : L 1 v * (1-B 1 v-3/2*tau 1 v) = 0 := by
        rw [he, ht]
        unfold L
        ring
      linarith [(mul_eq_zero.mp hz).resolve_left hl.ne']

/-- Full range of the dilaton bracket, including the plotted subdomain. -/
theorem bracket_pos {p b : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 < b) :
    0 < -(4*p-2)*b^p + b^(p+1) + 2*b*(b+1)^p + (4-4*p)*(b+1)^p := by
  let v := 1/(b+1)
  have hv : 0 < v := by unfold v; positivity
  have hv' : v < 1 := by unfold v; rw [div_lt_iff₀ (by positivity)]; linarith
  have ht : 0 < tau p v := Real.rpow_pos_of_pos (sub_pos.mpr hv') p
  have hl' : L p v = (b+2-2*p)/(b+1) := by
    unfold L v
    field_simp
    ring
  have hg : 0 < 1-B p v := by linarith [(refined hp hp' hv.le hv').2.2.2.1]
  have hpow : tau p v = b^p/(b+1)^p := by
    rw [tau, show 1-v = b/(b+1) by unfold v; field_simp; ring,
      Real.div_rpow hb.le (by positivity)]
  have hden' : 0 < (b+1)^p := Real.rpow_pos_of_pos (by positivity) p
  rw [Real.rpow_add_one hb.ne']
  convert mul_pos (mul_pos (show 0 < 2*b+4-4*p by linarith) hden') hg using 1
  unfold B slope
  rw [hpow, hl', div_div_eq_mul_div]
  unfold v
  field_simp
  ring_nf
  have hpos : 0 < 2 - p*2 + b := by linarith
  linear_combination 4*b^p*p * (mul_inv_cancel₀ hpos.ne')

/-- The exact arXiv (88) proposal, including its boundary value. -/
theorem appendixB :
(fun Z : ℝ → ℝ → ℝ =>
  (∀ N b : ℝ, 3 < N → N < 4 → 0 < b → b < 2 / 3 → 0 ≤ Z N b) ∧ Z 4 0 = 0)
(fun N b =>
  -(N - 2) * b ^ (N / 4) + b ^ (N / 4 + 1)
  + 2 * b * (b + 1) ^ (N / 4) + (4 - N) * (b + 1) ^ (N / 4)) := by
  constructor
  · intro N b hN hN' hb _
    have h := bracket_pos (p := N/4) (by linarith) (by linarith) hb
    rw [show 4*(N/4) = N by ring] at h
    exact h.le
  · norm_num

open Filter Topology

/-- Dimensionless entropy S/π and temperature 4πT along a state curve
parameterized by μ. The squared charge is proportional to q(μ)(μ+q(μ)). -/
def area (p : ℝ) (q : ℝ → ℝ) (m : ℝ) := m^2 * (1 + q m/m)^(2*p)
def temp (p : ℝ) (q : ℝ → ℝ) (m : ℝ) := 1 / (m * (1 + q m/m)^(2*p))

private theorem charge_deriv {m : ℝ} {q : ℝ → ℝ} (hm : 0 < m) (hq : 0 ≤ q m)
    (hd : DifferentiableAt ℝ q m)
    (hc : ∀ᶠ x in 𝓝 m, q x * (x + q x) = q m * (m + q m)) :
    HasDerivAt q (-q m/(m+2*q m)) m := by
  have h := hd.hasDerivAt.mul ((hasDerivAt_id' m).add hd.hasDerivAt)
  have hz := h.unique ((hasDerivAt_const m (q m * (m + q m))).congr_of_eventuallyEq hc)
  apply hd.hasDerivAt.congr_deriv
  rw [eq_div_iff (by positivity : m + 2*q m ≠ 0)]
  simp only [Pi.add_apply] at hz
  linarith

/-- Recover the fixed-charge logarithmic slope from the horizon data.
Local constancy of q(μ)(μ+q(μ)) includes the neutral solution. -/
theorem fixed_charge {p m : ℝ} {q : ℝ → ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hm : 0 < m) (hq : 0 ≤ q m) (hd : DifferentiableAt ℝ q m)
    (hc : ∀ᶠ x in 𝓝 m, q x * (x + q x) = q m * (m + q m)) :
    0 < deriv (area p q) m ∧
    area p q m / temp p q m * (deriv (temp p q) m / deriv (area p q) m) =
      slope p (q m/(m+q m)) ∧
    Real.sqrt (area p q m) * temp p q m = tau p (q m/(m+q m)) := by
  have hq' := charge_deriv hm hq hd hc
  have hi := hasDerivAt_id' m
  let H := 1+q m/m
  have hH : 0 < H := by unfold H; positivity
  have hH' : HasDerivAt (fun x => 1+q x/x) (-2*q m*H/(m*(m+2*q m))) m := by
    apply ((hq'.fun_div hi hm.ne').const_add 1).congr_deriv
    unfold H
    field_simp
    ring
  have hpow : HasDerivAt (fun x => (1+q x/x)^(2*p))
      (H^(2*p)*(-4*p*q m)/(m*(m+2*q m))) m := by
    apply (hH'.rpow_const (p := 2*p) (.inl hH.ne')).congr_deriv
    change -2*q m*H/(m*(m+2*q m)) * (2*p) * H^(2*p-1) = _
    rw [Real.rpow_sub_one hH.ne']
    field_simp
    ring
  have hP := Real.rpow_pos_of_pos hH (2*p)
  have hsum : 0 < m + 2*(1-p)*q m := by nlinarith
  have ha : HasDerivAt (area p q)
      (2*m*H^(2*p)*(m+2*(1-p)*q m)/(m+2*q m)) m := by
    apply ((hi.fun_pow 2).mul hpow).congr_deriv
    norm_num
    unfold H
    field_simp
    ring
  have ht := (hasDerivAt_const m (1:ℝ)).fun_div (hi.mul hpow)
    (show m * H^(2*p) ≠ 0 by positivity)
  have ht' : HasDerivAt (temp p q)
      ((-1)*(m+2*q m-4*p*q m)/(m^2*H^(2*p)*(m+2*q m))) m := by
    apply ht.congr_deriv
    simp only [Pi.mul_apply]
    unfold H
    field_simp
    ring
  refine ⟨by rw [ha.deriv]; positivity, ?_, ?_⟩
  · rw [ha.deriv, ht'.deriv, slope]
    have hl : L p (q m/(m+q m)) = (m+2*(1-p)*q m)/(m+q m) := by
      unfold L
      field_simp
      ring
    rw [hl, div_div_eq_mul_div]
    change m^2*H^(2*p) / (1/(m*H^(2*p))) * _ = _
    field_simp
    ring_nf
    have hpos : 0 < m + (q m*2 - q m*p*2) := by linarith
    linear_combination - (mul_inv_cancel₀ hpos.ne')
  · have h2 : H^(2*p) = (H^p)^2 := by
      rw [mul_comm (2:ℝ) p, Real.rpow_mul hH.le, Real.rpow_two]
    change Real.sqrt (m^2*H^(2*p)) * (1/(m*H^(2*p))) = _
    rw [h2, ← mul_pow, Real.sqrt_sq (by positivity), tau,
      show 1-q m/(m+q m) = H⁻¹ by unfold H; field_simp; ring, Real.inv_rpow hH.le]
    field_simp


/-- Normalized slope on the fixed-charge horizon data. Since A = S/π and
θ = 4πT, A√A dθ/dA = S^(3/2) U/α with α = 1/(4√π). -/
theorem physical_bound {p m : ℝ} {q : ℝ → ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hm : 0 < m) (hq : 0 ≤ q m) (hd : DifferentiableAt ℝ q m)
    (hc : ∀ᶠ x in 𝓝 m, q x * (x + q x) = q m * (m + q m)) :
    let A := area p q m
    let t := temp p q m
    let b := A * Real.sqrt A * (deriv (temp p q) m / deriv (area p q) m)
    b + 3/2 * (Real.sqrt A * t) ≤ 1 ∧
      (b + 3/2 * (Real.sqrt A * t) = 1 ↔ q m = 0 ∨ p = 1) := by
  obtain ⟨_,hs,ht⟩ := fixed_charge hp hp' hm hq hd hc
  let v := q m/(m+q m)
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v < 1 := by unfold v; rw [div_lt_iff₀ (by positivity)]; linarith
  have htemp : 0 < temp p q m := by unfold temp; positivity
  have hb : area p q m * Real.sqrt (area p q m) *
      (deriv (temp p q) m / deriv (area p q) m) = B p v := by
    unfold B v
    rw [← ht, ← hs]
    generalize area p q m = A
    generalize deriv (temp p q) m / deriv (area p q) m = d
    field_simp
  have hv0 : v = 0 ↔ q m = 0 := by
    unfold v
    rw [div_eq_zero_iff]
    simp [show m+q m ≠ 0 by positivity]
  dsimp only
  rw [hb, ht, ← hv0]
  exact (refined hp hp' hv hv').2.2.2

end Dilaton
