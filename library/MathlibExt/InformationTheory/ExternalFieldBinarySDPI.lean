/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace InformationTheory

open Real Set

/-- **A positive output tilt preserves the binary symmetric channel's KL contraction bound.**
Take a bit-flip channel of crossover probability $0<d<1$. Multiply the output-zero and
output-one probabilities by arbitrary positive weights $u,v$, then renormalize each input
row. If $T(p)$ is the resulting output bias at input bias $p$, then
$D(T(p)\Vert T(q))\le(1-2d)^2D(p\Vert q)$ for $0\le p\le1$ and $0<q<1$. Here $D$ is
Bernoulli relative entropy in nats, with zero mass contributing zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.10, Lemma 33.23, p. 655, in normalized binary channel coordinates.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem external_field_binary_sdpi {d u v : ℝ} (hd : d ∈ Ioo 0 1) (hu : 0 < u) (hv : 0 < v) :
    let a := d * v / ((1 - d) * u + d * v)
    let b := (1 - d) * v / (d * u + (1 - d) * v)
    let T := fun p : ℝ => (1 - p) * a + p * b
    let D := fun p q : ℝ => p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))
    ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ioo (0 : ℝ) 1, D (T p) (T q) ≤ (1 - 2 * d) ^ 2 * D p q := by
  intro a b T D
  let A := (1-d)*u+d*v; let B := d*u+(1-d)*v
  have d0 := hd.1; have dc := sub_pos.mpr hd.2
  have A0 : 0<A := add_pos (mul_pos dc hu) (mul_pos d0 hv)
  have B0 : 0<B := add_pos (mul_pos d0 hu) (mul_pos dc hv)
  have ta : a ∈ Ioo 0 1 := ⟨div_pos (mul_pos d0 hv) A0, (div_lt_one A0).mpr (by
    dsimp [A]; linarith [mul_pos dc hu])⟩
  have tb : b ∈ Ioo 0 1 := ⟨div_pos (mul_pos dc hv) B0, (div_lt_one B0).mpr (by
    dsimp [B]; linarith [mul_pos d0 hu])⟩
  have stable p (hp : p ∈ Icc (0:ℝ) 1) : T p ∈ Ioo 0 1 := by
    rcases hp.1.eq_or_lt with e|h
    · simpa [← e,T] using ta
    · have aux (i j : ℝ) (hi : 0 < i) (hj : 0 < j) : 0 <
        (1-p)*i+p*j := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp.2) hi.le)
        (mul_pos h hj)
      exact ⟨aux _ _ ta.1 tb.1, by
        dsimp [T]; linarith [aux _ _ (sub_pos.mpr ta.2) (sub_pos.mpr tb.2)]⟩
  let k := u*v/(A*B)
  have k0 : 0<k := div_pos (mul_pos hu hv) (mul_pos A0 B0)
  have k1 : k≤1 := (div_le_one (mul_pos A0 B0)).mpr (by
    have e : A*B-u*v=d*(1-d)*(u-v)^2 := by dsimp [A,B]; ring
    linarith [mul_nonneg (mul_pos d0 dc).le (sq_nonneg (u-v))])
  have slope : b-a=(1-2*d)*k := by
    change (1-d)*v/B-d*v/A=(1-2*d)*(u*v/(A*B)); field_simp [A0.ne',B0.ne']; dsimp [A,B]; ring
  have var p (hp : p ∈ Icc (0:ℝ) 1) : (b-a)^2*(p*(1-p)) ≤ (1-2*d)^2*(T p*(1-T p)) := by
    let x := (1-p)/A; let y := p/B
    have z : T p=v*(d*x+(1-d)*y) := by
      dsimp only [T,x,y]
      change (1-p)*(d*v/A)+p*((1-d)*v/B)=_
      ring
    have w : 1-T p=u*((1-d)*x+d*y) := by
      dsimp only [T,x,y]
      change 1-((1-p)*(d*v/A)+p*((1-d)*v/B))=_
      field_simp [A0.ne',B0.ne']
      dsimp [A,B]
      ring
    have xy : u*v*(x*y)=k*(p*(1-p)) := by dsimp [x,y,k]; ring
    have e : T p*(1-T p)=u*v*(x*y)+u*v*(d*(1-d))*(x-y)^2 := by rw [w,z]; ring
    have l : k*(p*(1-p)) ≤ T p*(1-T p) := by
      rw [e,xy]
      nlinarith [mul_nonneg (mul_pos (mul_pos hu hv) (mul_pos d0 dc)).le (sq_nonneg (x-y))]
    have kk : k^2 ≤ k := by nlinarith [mul_nonneg k0.le (sub_nonneg.mpr k1)]
    have r := mul_le_mul_of_nonneg_right kk (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
    rw [slope,mul_pow,mul_assoc]; exact mul_le_mul_of_nonneg_left (r.trans l) (sq_nonneg _)
  have formula p q (q0 : q ∈ Ioo (0:ℝ) 1) : D p q = -negMulLog p-negMulLog
      (1-p)-p*log q-(1-p)*log (1-q) := by
    have split (x y : ℝ) (hy : y≠0) : x*log (x/y)=x*log x-x*log y := by
      by_cases hx : x=0
      · simp [hx]
      · rw [log_div hx hy]; ring
    dsimp only [D,negMulLog_def]; rw [split _ _ q0.1.ne',split _ _ (sub_pos.mpr q0.2).ne']; ring
  have dD p x (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (D p) ((x-p)/(x*(1-x))) x := by
    have nb : D p =ᶠ[nhds x] fun t => -negMulLog p-negMulLog (1-p)-p*log t-(1-p)*log (1-t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz using formula p z hz
    have h := (((hasDerivAt_const x (-negMulLog p-negMulLog (1-p))).sub
      ((hasDerivAt_log hx.1.ne').const_mul p)).sub
      ((((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr hx.2).ne').const_mul (1-p)))
    apply HasDerivAt.congr_of_eventuallyEq _ nb
    change HasDerivAt (fun t => -negMulLog p-negMulLog (1-p)-p*log t-(1-p)*log (1-t)) _ x at h
    convert h using 1; dsimp only [id_eq]; field_simp [hx.1.ne',(sub_pos.mpr hx.2).ne']; ring
  have tD x : HasDerivAt T (b-a) x := by
    have h := (((hasDerivAt_id x).const_sub 1).mul_const a).add ((hasDerivAt_id x).mul_const b)
    change HasDerivAt T _ x at h
    convert h using 1
    ring
  have comp p x (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun q => (1-2*d)^2*D p q-D (T p) (T q))
      ((x-p)*((1-2*d)^2/(x*(1-x))-(b-a)^2/(T x*(1-T x)))) x := by
    have tx := stable x ⟨hx.1.le,hx.2.le⟩
    have h := ((dD p x hx).const_mul ((1-2*d)^2)).sub ((dD (T p) (T x) tx).comp x (tD x))
    have eq : T x-T p=(x-p)*(b-a) := by dsimp [T]; ring
    change HasDerivAt (fun q => (1-2*d)^2*D p q-D (T p) (T q)) _ x at h
    convert h using 1; rw [eq]; ring
  have coef x (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ (1-2*d)^2/(x*(1-x))-(b-a)^2/(T x*(1-T x)) := by
    have tx := stable x ⟨hx.1.le,hx.2.le⟩
    exact sub_nonneg.mpr ((div_le_div_iff₀ (mul_pos tx.1 (sub_pos.mpr tx.2)) (mul_pos hx.1
        (sub_pos.mpr hx.2))).mpr (var x ⟨hx.1.le,hx.2.le⟩))
  intro p hp q hq
  let gap := fun p q => (1-2*d)^2*D p q-D (T p) (T q)
  have inside (p : ℝ) (pp : p ∈ Ioo 0 1) : 0≤gap p q := by
    have zero : gap p p=0 := by simp [gap,D]
    rcases le_total p q with h|h
    · have sub : Icc p q ⊆ Ioo 0 1 := fun x hx => ⟨pp.1.trans_le hx.1,lt_of_le_of_lt hx.2 hq.2⟩
      have mono : MonotoneOn (gap p) (Icc p q) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (fun x hx => (comp p x (sub hx)).continuousAt.continuousWithinAt)
          (fun x hx => (comp p x (sub (interior_subset hx))).hasDerivWithinAt)
          (fun x hx => mul_nonneg (sub_nonneg.mpr (interior_subset hx).1) (coef x (sub
              (interior_subset hx))))
      exact zero ▸ mono (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    · have sub : Icc q p ⊆ Ioo 0 1 := fun x hx => ⟨hq.1.trans_le hx.1,lt_of_le_of_lt hx.2 pp.2⟩
      have anti : AntitoneOn (gap p) (Icc q p) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (fun x hx => (comp p x (sub hx)).continuousAt.continuousWithinAt)
          (fun x hx => (comp p x (sub (interior_subset hx))).hasDerivWithinAt)
          (fun x hx => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset hx).2)
            (coef x (sub (interior_subset hx))))
      exact zero ▸ anti (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  have cont (q : ℝ) (hq : q ∈ Ioo 0 1) : Continuous (fun p => D p q) := by
    simp_rw [formula _ _ hq]; fun_prop
  have cg : Continuous (fun p => gap p q) := ((cont q hq).const_mul _).sub ((cont _ (stable q
      ⟨hq.1.le,hq.2.le⟩)).comp (show Continuous T by dsimp [T]; fun_prop))
  have incl : Ioo (0:ℝ) 1 ⊆ {p | 0 ≤ gap p q} := fun p hp => inside p hp
  have all := closure_minimal incl (isClosed_le continuous_const cg)
  rw [closure_Ioo zero_ne_one] at all; exact sub_nonneg.mp (all hp)

end InformationTheory
