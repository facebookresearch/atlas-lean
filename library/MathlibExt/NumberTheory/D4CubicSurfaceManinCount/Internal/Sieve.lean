/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal.Smooth

@[expose] public section

namespace MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal

namespace Descent
open Filter
variable {B : ℝ} {p : Frame} {t : Triple}
variable {s : Spine}
variable {a j k x y : ℤ} {v w z : Pair}
open Finset
open MeasureTheory
namespace Smooth
open Average
variable {x : Space}
namespace Sieve
open Grid
variable {b c q : ℤ} {X Y T : ℝ}
variable {D : ℕ}
open Cusp
namespace Tiles

structure Map2 where
  x : ℝ
  y : ℝ
  dx : ℝ
  dy : ℝ
  hx : 0 < dx
  hy : 0 < dy

noncomputable def Map2.pt (g : Map2) (v : Pair) : Plane :=
  (g.x + v.1*g.dx,g.y + v.2*g.dy)

noncomputable def Map2.ind (g : Map2) (x : Plane) : Pair :=
  (⌊(x.1-g.x)/g.dx⌋,⌊(x.2-g.y)/g.dy⌋)

def Map2.pixel (g : Map2) (v : Pair) : Set Plane := {x | g.ind x = v}

private lemma interval_mem {x z d : ℝ} (hd : 0 < d) (i : ℤ) :
    ⌊(x-z)/d⌋ = i ↔ x ∈ Set.Ico (z+i*d) (z+i*d+d) := by
  rw [Int.floor_eq_iff,le_div_iff₀ hd,div_lt_iff₀ hd,Set.mem_Ico]
  constructor <;> intro h <;> constructor <;> linarith

private lemma pixel_eq (g : Map2) (v : Pair) : g.pixel v =
    Set.Ico (g.pt v).1 ((g.pt v).1+g.dx) ×ˢ Set.Ico (g.pt v).2 ((g.pt v).2+g.dy) := by
  ext x
  simp only [Map2.pixel,Set.mem_ofPred_eq,Map2.ind,Prod.ext_iff,Set.mem_prod,Map2.pt]
  rw [interval_mem g.hx,interval_mem g.hy]

private lemma pixel_volume (g : Map2) (v : Pair) : volume.real (g.pixel v) = g.dx*g.dy := by
  rw [pixel_eq,measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,
    Real.volume_Ico,ENNReal.toReal_mul,add_sub_cancel_left,add_sub_cancel_left,
    ENNReal.toReal_ofReal g.hx.le,ENNReal.toReal_ofReal g.hy.le]

variable {g : Map2}

private lemma pixel_area {ι : Type} {f : ι → Pair} {S : Finset ι} (hf : Set.InjOn f S) :
    volume.real (⋃ v ∈ S, g.pixel (f v)) = S.card*(g.dx*g.dy) := by
  rw [measureReal_biUnion_finset _ _ ?_]
  · simp [pixel_volume]
  · intro v hv w hw ne
    exact Set.disjoint_left.mpr fun x h1 h2 => ne (hf hv hw (Eq.trans (Eq.symm h1) h2))
  · intro i _; rw [pixel_eq]; exact measurableSet_Ico.prod measurableSet_Ico
  · intro i _
    rw [pixel_eq,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico]
    finiteness

variable {m b c u : ℤ} {d : ℤ → Pair}

def rounded (m b c u : ℤ) (d : ℤ → Pair) (v : Pair) : Pair :=
  v - d ((lin b c v-u)%m)

private lemma rounded_sol (hd : ∀ i, sol m b c i (d i)) (v : Pair) : sol m b c u (rounded m b c u d
    v) := by
  let i := (lin b c v-u)%m
  have h : m ∣ (lin b c v-u)-i := by
    apply Int.modEq_iff_dvd.mp
    simp [i,Int.ModEq]
  unfold sol
  convert dvd_sub h (hd i) using 1
  change lin b c (v - d i) - u = _
  simp [lin]; ring

private lemma add_shift {v : Pair} (hv : sol m b c u v) (hd : ∀ i, sol m b c i (d i))
    {i : ℤ} (hi : i ∈ mods m) : (lin b c (v+d i)-u)%m = i := by
  have h : m ∣ lin b c (v+d i)-u-i := by
    convert dvd_add hv (hd i) using 1
    simp [lin]; ring
  have he := Int.modEq_iff_dvd.mpr h
  unfold Int.ModEq at he
  exact he.symm.trans (Int.emod_eq_of_lt (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)

private lemma pixels_round (hm : 0 < m) (hd : ∀ i, sol m b c i (d i)) (S : Finset Pair)
    (hS : ∀ v ∈ S, sol m b c u v) :
    {x : Plane | rounded m b c u d (g.ind x) ∈ S} =
      ⋃ z ∈ S ×ˢ mods m, g.pixel (z.1+d z.2) := by
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Map2.pixel]
  constructor
  · intro h
    exact ⟨(rounded m b c u d (g.ind x),(lin b c (g.ind x)-u)%m),
      mem_product.mpr ⟨h,mem_mods hm _⟩, (sub_add_cancel _ _).symm⟩
  · rintro ⟨⟨v,i⟩,h,hx⟩
    obtain ⟨hv,hi⟩ := mem_product.mp h
    change g.ind x = v+d i at hx
    rw [hx,rounded,add_shift (hS v hv) hd hi,add_sub_cancel_right]
    exact hv

private lemma area_round (hm : 0 < m) (hd : ∀ i, sol m b c i (d i)) (S : Finset Pair)
    (hS : ∀ v ∈ S, sol m b c u v) :
    volume.real {x : Plane | rounded m b c u d (g.ind x) ∈ S} = S.card*(m:ℝ)*(g.dx*g.dy) := by
  rw [pixels_round hm hd S hS,pixel_area]
  · rw [card_product,Nat.cast_mul,show ((mods m).card:ℝ) = m by exact_mod_cast mods_card hm]
  rintro ⟨v,i⟩ hv ⟨w,j⟩ hw e
  obtain ⟨hv,hi⟩ := mem_product.mp hv
  obtain ⟨hw,hj⟩ := mem_product.mp hw
  change v+d i = w+d j at e
  have he := add_shift (hS v hv) hd hi
  rw [e,add_shift (hS w hw) hd hj] at he
  change j = i at he
  subst j
  exact Prod.ext (add_right_cancel e) rfl

private lemma rounding_error {X Y : ℝ} (hd : ∀ i, near X Y (d i)) (x : Plane) :
    |(g.pt (rounded m b c u d (g.ind x))).1 - x.1| ≤ (X+1)*g.dx ∧
    |(g.pt (rounded m b c u d (g.ind x))).2 - x.2| ≤ (Y+1)*g.dy := by
  have hx : x ∈ g.pixel (g.ind x) := rfl
  rw [pixel_eq] at hx
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hx
  let i := (lin b c (g.ind x)-u)%m
  obtain ⟨hs,ht⟩ := hd i
  rw [abs_le] at hs ht
  change |(g.pt (g.ind x - d i)).1 - x.1| ≤ _ ∧ |(g.pt (g.ind x - d i)).2 - x.2| ≤ _
  simp only [Map2.pt,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,abs_le] at *
  have hg := g.hx
  have hk := g.hy
  constructor <;> constructor <;> nlinarith

end Tiles

noncomputable def poly (v : Plane) := (1-v.1-v.2)*v.1*v.2
noncomputable def gauge (v : Plane) := max (max |1-v.1-v.2| |v.1|) (max |v.2| |poly v|)
noncomputable def vol (L : ℝ) := volume.real {v : Plane | arch L v}

private lemma poly_cont : Continuous poly := by unfold poly; fun_prop
private lemma gauge_cont : Continuous gauge := by unfold gauge poly; fun_prop

private lemma arch_gauge {t : ℝ} {v : Plane} : arch t v ↔ poly v ≠ 0 ∧ gauge v ≤ t := by
  dsimp [arch,gauge,poly]; simp only [max_le_iff]; tauto

private lemma arch_meas (t : ℝ) : MeasurableSet {v : Plane | arch t v} := by
  simp only [arch_gauge,Set.ofPred_and]
  exact (isOpen_ne_fun poly_cont continuous_const).measurableSet.inter
    (isClosed_le gauge_cont continuous_const).measurableSet

private lemma ae_neq_real (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := Measure.ae_ne volume a

private lemma ae_poly (a : ℝ) : ∀ᵐ v : Plane, poly v ≠ a := by
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae (isOpen_ne_fun poly_cont
      continuous_const).measurableSet]
  filter_upwards [ae_neq_real 0] with x hx
  by_cases h : ∃ y, poly (x,y) = a
  · obtain ⟨y,hy⟩ := h
    filter_upwards [ae_neq_real y,ae_neq_real (1-x-y)] with z hz hz'
    intro he
    dsimp [poly] at he hy
    exact mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr hz)) (sub_ne_zero.mpr hz')
      (by linear_combination hy - he)
  · exact Eventually.of_forall (fun y he => h ⟨y,he⟩)

private lemma ae_gauge (a : ℝ) : ∀ᵐ v : Plane, gauge v ≠ a := by
  have H (b : ℝ) : ∀ᵐ v : Plane, 1-v.1-v.2 ≠ b ∧ v.1 ≠ b ∧ v.2 ≠ b ∧ poly v ≠ b := by
    have hc : ∀ᵐ v : Plane, 1-v.1-v.2 ≠ b ∧ v.1 ≠ b ∧ v.2 ≠ b := by
      rw [Measure.volume_eq_prod]
      apply (Measure.ae_prod_iff_ae_ae ?_).mpr
      · filter_upwards [ae_neq_real b] with x hx
        filter_upwards [ae_neq_real b,ae_neq_real (1-x-b)] with y hy hy'
        exact ⟨fun e => hy' (by linarith), hx,hy⟩
      · simp only [Set.ofPred_and]
        exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet.inter
          ((isOpen_ne_fun continuous_fst continuous_const).measurableSet.inter
            (isOpen_ne_fun continuous_snd continuous_const).measurableSet)
    filter_upwards [hc,ae_poly b] with v hv hp
    exact ⟨hv.1,hv.2.1,hv.2.2,hp⟩
  filter_upwards [H a,H (-a)] with v h k
  have aux {u : ℝ} (hu : u ≠ a) (hv : u ≠ -a) : |u| ≠ a := by
    rcases le_total 0 u with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact fun e => hv (by linarith)
  have mx {u v : ℝ} (hu : u ≠ a) (hv : v ≠ a) : max u v ≠ a := by
    rcases le_total u v with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact mx (mx (aux h.1 k.1) (aux h.2.1 k.2.1))
    (mx (aux h.2.2.1 k.2.2.1) (aux h.2.2.2 k.2.2.2))

private lemma arch_support {x : Plane} {L : ℝ} (hx : arch L x) : ‖x‖ ≤ L := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨hx.2.2.1,hx.2.2.2.1⟩

private lemma arch_tendsto {ι : Type} {l : Filter ι} {u : ι → Plane} {x : Plane} {R : ι → ℝ} {t : ℝ}
    (hu : Tendsto u l (nhds x)) (ht : Tendsto R l (nhds t))
    (hp : poly x ≠ 0) (hg : gauge x ≠ t) :
    ∀ᶠ n in l, arch (R n) (u n) ↔ arch t x := by
  have hg' := (gauge_cont.tendsto x).comp hu
  have hp' := ((poly_cont.tendsto x).comp hu).eventually (eventually_ne_nhds hp)
  rcases lt_or_gt_of_ne hg with h|h
  · filter_upwards [hp',hg'.eventually_lt ht h] with n hn h'
    exact iff_of_true (arch_gauge.mpr ⟨hn,h'.le⟩) (arch_gauge.mpr ⟨hp,h.le⟩)
  · filter_upwards [ht.eventually_lt hg' h] with n hn
    exact iff_of_false (fun he => hn.not_ge (arch_gauge.mp he).2) (fun he => h.not_ge (arch_gauge.mp
        he).2)

open Classical in
private lemma vol_tendsto {L : ℝ} {f : ℕ → Plane → Plane} {t : ℕ → ℝ}
    (hm : ∀ n, MeasurableSet {x | arch (t n) (f n x)})
    (ht : Tendsto t atTop (nhds L))
    (he : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x, dist (f n x) x < ε) :
    Tendsto (fun n => volume.real {x : Plane | arch (t n) (f n x)}) atTop (nhds (vol L)) := by
  let F (n : ℕ) := ({x | arch (t n) (f n x)} : Set Plane).indicator (fun _ => (1:ℝ))
  let G := ({x | arch L x} : Set Plane).indicator (fun _ => (1:ℝ))
  let K := Metric.closedBall (0:Plane) (L+2)
  have hi : Integrable (K.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) volume :=
    Eventually.of_forall fun n => (measurable_const.indicator (hm n)).aestronglyMeasurable
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x : Plane, ‖F n x‖ ≤ K.indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [he 1 zero_lt_one,ht.eventually (gt_mem_nhds
        (by linarith : L < L+1))] with n hn ht'
    apply Eventually.of_forall
    intro x
    by_cases ha : arch (t n) (f n x)
    · have hx : x ∈ K := by
        rw [Metric.mem_closedBall,dist_zero_right]
        have htri := dist_triangle x (f n x) 0
        rw [dist_zero_right,dist_zero_right,dist_comm x] at htri
        linarith [arch_support ha,hn x]
      unfold F
      rw [Set.indicator_of_mem (show x ∈ {x | arch (t n) (f n x)} from ha),Set.indicator_of_mem
          hx,norm_one]
    · unfold F
      rw [Set.indicator_of_notMem (show x ∉ {x | arch (t n) (f n x)} from ha),norm_zero]
      simp only [Set.indicator]; split <;> norm_num
  have hlim : ∀ᵐ x, Tendsto (fun n => F n x) atTop (nhds (G x)) := by
    filter_upwards [ae_poly 0,ae_gauge L] with x hx hx'
    have hfx : Tendsto (fun n => f n x) atTop (nhds x) := Metric.tendsto_nhds.mpr
      fun ε hε => (he ε hε).mono fun _ hn => hn x
    apply tendsto_const_nhds.congr'
    filter_upwards [arch_tendsto hfx ht hx hx'] with n hn
    simp [G,F,Set.indicator,hn]
  have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbound hi hlim
  simpa only [F,G,integral_indicator_const _ (hm _), integral_indicator_const _ (arch_meas L),
    smul_eq_mul,mul_one,vol] using h

lemma continuous_vol : Continuous vol := by
  apply continuous_iff_continuousAt.mpr
  intro L
  apply tendsto_of_seq_tendsto
  intro t ht
  exact vol_tendsto (f := fun _ x => x) (fun i => arch_meas (t i)) ht
    (fun ε he => Eventually.of_forall fun _ x => by simpa using he)

private lemma vol_uniform (K : ℝ) {ε : ℝ} (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ t ∈ Set.Icc 0 K, ∀ f : Plane → Plane, MeasurableSet {x | arch t (f x)} →
      (∀ x, dist (f x) x ≤ δ) → |volume.real {x | arch t (f x)} - vol t| ≤ ε := by
  by_contra! h
  choose t ht f hm hd hn using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨L,_,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq ht
  have hδ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hφ.tendsto_atTop
  have hF := vol_tendsto (f := f ∘ φ) (fun n => hm (φ n)) hl (by
    intro e h0
    filter_upwards [hδ.eventually (gt_mem_nhds h0)] with n h'
    exact fun x => (hd (φ n) x).trans_lt h')
  have hg := (continuous_vol.tendsto L).comp hl
  have hh := (hF.sub hg).abs
  rw [sub_self,abs_zero] at hh
  obtain ⟨n,hlt⟩ := (hh.eventually (gt_mem_nhds he)).exists
  exact (hn (φ n)).not_ge (le_of_lt hlt)

lemma vol_pos {L : ℝ} (h : 1 < L) : 0 < vol L := by
  let S := {x : Plane | poly x ≠ 0 ∧ gauge x < L}
  have ho : IsOpen S := (isOpen_ne_fun poly_cont continuous_const).inter
    (isOpen_lt gauge_cont continuous_const)
  have hn : S.Nonempty := by
    refine ⟨(1/3,1/3),?_⟩
    norm_num [S,gauge,poly,max_def]; linarith
  have hsub : S ⊆ {x : Plane | arch L x} := fun _ ht => arch_gauge.mpr ⟨ht.1,ht.2.le⟩
  have hsup : {x : Plane | arch L x} ⊆ Metric.closedBall 0 L := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]; exact arch_support hx
  exact ENNReal.toReal_pos ((ho.measure_pos volume hn).trans_le (measure_mono hsub)).ne'
    (measure_lt_top_mono hsup (isCompact_closedBall _ _).measure_lt_top).ne

open Tiles

noncomputable def grid (D : ℕ) (hp : Valid p) (r : Residue) : Map2 :=
  have hm : 0 < (modulus D:ℝ) := by exact_mod_cast mod_pos D
  have h1 := hp.hq
  have h2 := hp.hb
  have h3 := hp.hc
  ⟨p.b*(r.2.1:ℝ)/p.q,p.c*(r.2.2:ℝ)/p.q,p.b*(modulus D:ℝ)/p.q,p.c*(modulus D:ℝ)/p.q,
    by positivity,by positivity⟩

private lemma grid_pt (D : ℕ) (hp : Valid p) (r : Residue) (v : Pair) :
    (grid D hp r).pt v = scaled p (expand D r v) := by
  dsimp [grid,Map2.pt,scaled,expand]; push_cast; congr 1 <;> ring

private lemma grid_area (D : ℕ) (hp : Valid p) (r : Residue) :
    (p.a:ℝ)*((grid D hp r).dx * (grid D hp r).dy) = (modulus D:ℝ)^2 / p.d := by
  have h := hp.hq
  have hd := hp.hd
  have hk : (p.q:ℝ)^2 = p.d*(p.a*p.b*p.c:ℝ) := by exact_mod_cast hp.key
  dsimp [grid]; field_simp
  rw [hk]; ring

private lemma layer_measure {r : Residue} (hp : Valid p) (hr : r ∈ packets D p)
    {d : ℤ → Pair} (hd : ∀ i, sol p.a p.b p.c i (d i)) (B : ℝ) :
    let g := grid D hp r
    let F := fun x => g.pt (rounded p.a p.b p.c (residTarget D p r) d (g.ind x))
    MeasurableSet {x | arch (level B p) (F x)} ∧
    volume.real {x | arch (level B p) (F x)} =
      ((layer D B p r).ncard:ℝ) * ((modulus D:ℝ)^2/p.d) := by
  intro g F
  have hf := (layer_bij hp B hr).finite_iff_finite.mpr (finite_toSet _)
  let S := hf.toFinset
  have hs : ∀ v ∈ S, sol p.a p.b p.c (residTarget D p r) v := fun v hv =>
    (hf.mem_toFinset.mp hv).1
  have he : {x | arch (level B p) (F x)} =
      {x | rounded p.a p.b p.c (residTarget D p r) d (g.ind x) ∈ S} := by
    ext x
    simp only [Set.mem_ofPred_eq,S,Set.Finite.mem_toFinset,layer,F,g,grid_pt]
    exact (and_iff_right (rounded_sol hd _)).symm
  rw [he]
  constructor
  · rw [pixels_round hp.ha hd S hs]
    apply Finset.measurableSet_biUnion
    intro i _
    rw [pixel_eq]; exact measurableSet_Ico.prod measurableSet_Ico
  · rw [area_round hp.ha hd S hs,mul_assoc,grid_area]
    rw [Set.ncard_eq_toFinset_card _ hf]

def Fine (p : Frame) (η : ℝ) : Prop :=
  (p.b:ℝ) ≤ η*p.q ∧ (p.c:ℝ) ≤ η*p.q ∧
    Grid.mesh p.a p.b p.c (η*p.q/p.b) (η*p.q/p.c)

private lemma scale_err {η δ : ℝ} (e : η = δ / (3 * (modulus D : ℝ)))
    (hb : 0 < b) (hq : 0 < q) (hb' : (b : ℝ) ≤ η * q) :
    (2*(η*q/b)+1)*(b*(modulus D:ℝ)/q) ≤ δ := by
  have h : (0:ℝ) < modulus D := by exact_mod_cast mod_pos D
  rw [e] at hb' ⊢
  field_simp at hb' ⊢
  linarith

private lemma relaxed_uniform (K : ℝ) (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {B : ℝ} {p : Frame}, Valid p → level B p ∈ Set.Icc 0 K →
      Fine p η → |((relaxed D B p).card:ℝ) - p.d*ratio D p*vol (level B p)| ≤ ε*p.d := by
  obtain ⟨δ,hd,h⟩ := vol_uniform K he
  have hm : 0 < (modulus D:ℝ) := by exact_mod_cast mod_pos D
  let η := δ/(3*(modulus D:ℝ))
  refine ⟨η,by unfold η; positivity,?_⟩
  intro B p hp hl hF
  have hd' := hp.hd
  obtain ⟨hb,hc,hmesh⟩ := hF
  choose d hsol hnear using Grid.mesh.cover hmesh hp.ab
  let V := vol (level B p)
  have hpacket (r : Residue) (hr : r ∈ packets D p) :
      |((layer D B p r).ncard:ℝ) - p.d*V/(modulus D:ℝ)^2| ≤ ε*p.d/(modulus D:ℝ)^2 := by
    let g := grid D hp r
    let F := fun x => g.pt (rounded p.a p.b p.c (residTarget D p r) d (g.ind x))
    have hh := layer_measure hp hr hsol B
    have he := h (level B p) hl F hh.1 (by
      intro x
      rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
      have h' := rounding_error (g := g) (m := p.a) (b := p.b) (c := p.c)
        (u := residTarget D p r) hnear x
      exact ⟨h'.1.trans (scale_err rfl hp.hb hp.hq hb),h'.2.trans (scale_err rfl hp.hc hp.hq hc)⟩)
    rw [show volume.real {x | arch (level B p) (F x)} = _ from hh.2] at he
    have h0 : (0:ℝ) < p.d := by positivity
    have h1 := mul_le_mul_of_nonneg_right he (div_pos h0 (pow_pos hm 2)).le
    rw [← abs_of_pos (div_pos h0 (pow_pos hm 2)),← abs_mul] at h1
    convert h1 using 1
    · congr 1; unfold V; field_simp
    · rw [abs_of_pos (div_pos h0 (pow_pos hm 2))]; ring
  rw [packet_count hp B D,Nat.cast_sum,ratio_eq hp D]
  have hc' : ((packets D p).card:ℝ) ≤ (modulus D:ℝ)^2 := by exact_mod_cast packets_card hp D
  rw [show (p.d:ℝ)*(((packets D p).card:ℝ)/(modulus D:ℝ)^2)*vol (level B p) =
      ∑ _ ∈ packets D p, (p.d:ℝ)*V/(modulus D:ℝ)^2 by rw [sum_const,nsmul_eq_mul]; unfold V; ring,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hpacket).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ ε*p.d/(modulus D:ℝ)^2)).trans_eq
    (by field_simp)

noncomputable def aspect (p : Frame) := ((p.a:ℝ)+p.b+p.c)/p.q

noncomputable def remainder (p : Frame) (H T : ℝ) :=
  T*(1+err p H T) + 32*H*p.d*aspect p

private lemma aspect_pos (hp : Valid p) : 0 < aspect p := by
  have h := hp.hq
  have h1 := hp.ha
  have h2 := hp.hb
  have h3 := hp.hc
  unfold aspect; positivity

private lemma rem_pos (hp : Valid p) {H : ℝ} (hh : 0 < H) (ht : 0 < T) : 0 < remainder p H T := by
  have ha := aspect_pos hp
  have hd := hp.hd
  unfold remainder err; positivity

private lemma small_rem {H : ℝ} (hp : Valid p) (hh : 0 < H) (ht : 0 < T) :
    T * (small p.a p.b p.c (side p.q p.b (8*H)/T) (side p.q p.c (8*H)/T)).card ≤
      remainder p H T := by
  have ha := hp.ha
  have hb := hp.hb
  have hc := hp.hc
  have hq := hp.hq
  have hd := hp.hd
  have he : (p.q:ℝ)^2 = p.d*(p.a*p.b*p.c:ℝ) := by exact_mod_cast hp.key
  have aux : T * (2*(side p.q p.b (8*H)/T)/p.a + 2*(side p.q p.c (8*H)/T)/p.a) =
      32*H*p.d*(((p.b:ℝ)+p.c)/p.q) := by
    unfold side
    field_simp
    rw [he]; ring
  refine (mul_le_mul_of_nonneg_left (small_axes ha hp.ab hp.ac
    (show 0 ≤ side p.q p.b (8*H)/T by unfold side; positivity)
    (show 0 ≤ side p.q p.c (8*H)/T by unfold side; positivity)) ht.le).trans ?_
  unfold remainder err
  apply le_trans (b := T*(1+(offAxis p.a p.b p.c (side p.q p.b (8*H)/T)
      (side p.q p.c (8*H)/T)).card) + 32*H*p.d*(((p.b:ℝ)+p.c)/p.q))
  · rw [← aux]; exact le_of_eq (by ring)
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h : (0:ℝ) < p.a := by positivity
    unfold aspect; gcongr; linarith

private lemma coarse_rem {η H : ℝ} (hp : Valid p) (hh : 1 ≤ H) (ht : 1 ≤ T)
    (he : 0 < η) (he' : η ≤ 1) (hb : (p.b : ℝ) ≤ η * p.q) (hc : (p.c : ℝ) ≤ η * p.q)
    (hn : ¬Fine p η) : η^2 * p.d ≤ 4*remainder p H T := by
  have ha := hp.ha
  have hq := hp.hq
  have h1 := hp.hb
  have h2 := hp.hc
  have h3 := hp.hd
  have h0 := zero_lt_one.trans_le hh
  have ht' := zero_lt_one.trans_le ht
  let X := η*p.q/p.b
  let Y := η*p.q/p.c
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  have hm : ¬Grid.mesh p.a p.b p.c (X/1) (Y/1) := by
    rw [div_one,div_one]; exact fun h => hn ⟨hb,hc,h⟩
  have hvol := thin_volume ha hx hy zero_lt_one ht hm
  have hs : (small p.a p.b p.c (X/T) (Y/T)).card ≤
      (small p.a p.b p.c (side p.q p.b (8*H)/T) (side p.q p.c (8*H)/T)).card := by
    apply card_le_card
    intro v hv
    obtain ⟨⟨hx,hy⟩,hd⟩ := mem_small.mp hv
    have hle : η ≤ 2*(8*H) := by linarith
    apply mem_small.mpr
    refine ⟨⟨hx.trans ?_,hy.trans ?_⟩,hd⟩
    · unfold X side; gcongr
    · unfold Y side; gcongr
  have ha' : 0 < (p.a:ℝ) := by positivity
  have hxy : X*Y = η^2*p.d*p.a := by
    have hk : (p.q:ℝ)^2 = p.d*(p.a*p.b*p.c:ℝ) := by exact_mod_cast hp.key
    unfold X Y; field_simp; rw [hk]; ring
  rw [hxy,mul_le_mul_iff_left₀ ha'] at hvol
  apply hvol.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (small_rem hp h0 ht') (by norm_num : (0:ℝ)≤4))
  rw [← mul_assoc]
  exact mul_le_mul (by linarith) (Nat.cast_le.mpr hs) (by positivity) (by positivity)

private lemma near_of_screen {H : ℝ} (hp : Valid p) (h : level B p ≤ H) (hh : 0 < H)
    (f : Screen D B p (liftPair p v)) :
    near (side p.q p.b (8*H)/2) (side p.q p.c (8*H)/2) v := by
  have ha := (arch_iff hp f.lin).mpr ⟨f.nz,f.ht⟩
  have hq := hp.hq
  have aux {i j : ℤ} (hi : 0 < i) (hx : |(i:ℝ)*j/p.q| ≤ level B p) :
      |(j:ℝ)| ≤ side p.q i (8*H)/2 := by
    rw [abs_div,abs_mul,abs_of_pos
        (by positivity : (0:ℝ) < i),abs_of_pos (by positivity : (0:ℝ)<p.q)] at hx
    have he := hx.trans (h.trans (show H ≤ 8*H by linarith))
    unfold side; field_simp at he ⊢; linarith
  exact ⟨aux hp.hb ha.2.2.1,aux hp.hc ha.2.2.2.1⟩

private lemma vol_bound {L H : ℝ} (hl : L ≤ H) (he : 0 < H) : vol L ≤ 4*H^2 := by
  have hs : {x : Plane | arch L x} ⊆ Set.Icc (-H) H ×ˢ Set.Icc (-H) H := by
    intro x hx
    exact ⟨abs_le.mp (hx.2.2.1.trans hl),abs_le.mp (hx.2.2.2.1.trans hl)⟩
  unfold vol
  apply (measureReal_mono hs ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).trans
  rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith)]
  exact le_of_eq (by ring)

noncomputable def predicted (D : ℕ) (B : ℝ) (p : Frame) := p.d * ratio D p * vol (level B p)

private lemma predicted_bounds {H : ℝ} (hp : Valid p) (hH : 0 < H) (hl : level B p ≤ H) :
    predicted D B p ∈ Set.Icc 0 (4*H^2*p.d) := by
  obtain ⟨hr,hr'⟩ := ratio_unit D p
  have hn : 0 ≤ vol (level B p) := measureReal_nonneg
  have hd := hp.hd
  unfold predicted
  refine ⟨by positivity,?_⟩
  apply le_trans (b := (p.d:ℝ)*1*(4*H^2))
  · have hv := vol_bound hl hH
    gcongr
  exact le_of_eq (by ring)

open Classical in
private lemma elem_compare {H : ℝ} (hp : Valid p) (D : ℕ) (hH : 0 < H) (hl : level B p ≤ H)
    (ht : 1 ≤ T) :
    ((relaxed D B p).card:ℝ) - (patch B p).card ≤
      27648*H^2*p.d*recip D p.q + 12*(large D p.q).card * remainder p H T := by
  have hq := hp.hq
  have hb := hp.hb
  have hc := hp.hc
  have hx : 0 < side p.q p.b (8*H) := by unfold side; positivity
  have hy : 0 < side p.q p.c (8*H) := by unfold side; positivity
  apply (sieve_cost hp D hx hy ht (fun _ hv => near_of_screen hp hl hH (mem_filter.mp hv).2)).trans
  apply add_le_add
  · rw [mul_assoc (108:ℝ),mul_div_assoc,side_vol hp.ha hb hc hp.key]
    exact le_of_eq (by ring)
  · rw [mul_assoc (12:ℝ) T,← mul_assoc _ (12:ℝ),mul_comm ((large D p.q).card:ℝ) 12]
    exact mul_le_mul_of_nonneg_left (small_rem hp hH (zero_lt_one.trans_le ht)) (by positivity)

open Classical in
private lemma rough_upper {H : ℝ} (hp : Valid p) (hH : 1 ≤ H) (hl : level B p ≤ H)
    (ht : 1 ≤ T) : ((patch B p).card:ℝ) ≤ 11264*H^2*p.d + 4*remainder p H T := by
  have hh := zero_lt_one.trans_le hH
  have hq := hp.hq
  have hd := hp.hd
  have ht' := zero_lt_one.trans_le ht
  have hr := rem_pos hp hh ht'
  rcases (patch B p).eq_empty_or_nonempty with he|⟨w,hw⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  let X := side p.q p.b (8*H)
  let Y := side p.q p.c (8*H)
  have hx (v) (hv : v ∈ patch B p) : near (X/2) (Y/2) v :=
    near_of_screen hp hl hh (mem_filter.mp (patch_sub 0 _ _ hv)).2
  have hn : (liftPair p w).u*w.1*w.2 ≠ 0 := (mem_filter.mp hw).2.nz
  have h1 : (1:ℝ) ≤ |(w.1:ℝ)| := by exact_mod_cast (show 1 ≤ |w.1| from
    abs_pos.mpr (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2)
  have h2 : (1:ℝ) ≤ |(w.2:ℝ)| := by exact_mod_cast (show 1 ≤ |w.2| from
    abs_pos.mpr (mul_ne_zero_iff.mp hn).2)
  have hsub : patch B p ⊆ boxPairs p.a p.b p.c p.q X Y := by
    intro v hv
    obtain ⟨hu,hw⟩ := hx v hv
    rw [abs_le] at hu hw
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_band.mpr ?_,mem_band.mpr ?_⟩,
      (mem_filter.mp (mem_filter.mp hv).1).2⟩ <;> constructor <;> linarith
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  apply (upper_box hp.ha hp.ab hp.ac
      (by linarith [(hx w hw).1]) (by linarith [(hx w hw).2]) ht p.q).trans
  apply add_le_add
  · unfold X Y
    rw [mul_assoc,mul_div_assoc,side_vol hp.ha hp.hb hp.hc hp.key]
    exact le_of_eq (by ring)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact le_add_of_nonneg_right (by have he := aspect_pos hp; positivity)

private theorem point_estimate {H ε : ℝ} (hH : 1 ≤ H) (he : 0 < ε) (D : ℕ) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {B T : ℝ} {p : Frame}, Valid p → level B p ∈ Set.Icc 0 H →
    1 ≤ T → aspect p ≤ η →
    |((patch B p).card:ℝ) - predicted D B p| ≤ ε*p.d + 27648*H^2*p.d*recip D p.q +
      (C+12*(large D p.q).card)*remainder p H T := by
  obtain ⟨η,hη,hu⟩ := relaxed_uniform H D he
  let δ := min η 1
  have hd : 0 < δ := lt_min hη zero_lt_one
  have he' : δ ≤ η := min_le_left _ _
  have hd' : δ ≤ 1 := min_le_right _ _
  have hh := zero_lt_one.trans_le hH
  let C := 4+45056*H^2/δ^2
  have hc : 0 < C := by unfold C; positivity
  refine ⟨δ,C,hd,hc,?_⟩
  intro B T p hp hl ht hb
  have hq := hp.hq
  have h1 : (0:ℝ) < p.a := by exact_mod_cast hp.ha
  have h2 : (0:ℝ) < p.b := by exact_mod_cast hp.hb
  have h3 : (0:ℝ) < p.c := by exact_mod_cast hp.hc
  have h4 := hp.hd
  have hr := rem_pos hp hh (zero_lt_one.trans_le ht)
  have hnon := recip_nn D p.q
  have hdiv := (div_le_iff₀ (by positivity : (0:ℝ)<p.q)).mp hb
  have hbp : (p.b:ℝ) ≤ δ*p.q := by linarith
  have hcp : (p.c:ℝ) ≤ δ*p.q := by linarith
  by_cases hf : Fine p δ
  · have hf' : Fine p η := by
      obtain ⟨_,_,v,w,hv,hw,⟨v1,v2⟩,⟨w1,w2⟩,hn⟩ := hf
      exact ⟨hbp.trans (by gcongr),hcp.trans (by gcongr),v,w,hv,hw,
        ⟨v1.trans (by gcongr),v2.trans (by gcongr)⟩,⟨w1.trans (by gcongr),w2.trans (by gcongr)⟩,hn⟩
    have hgap := elem_compare hp D hh hl.2 ht
    have hs : ((patch B p).card:ℝ) ≤ (relaxed D B p).card := Nat.cast_le.mpr (card_le_card
        (patch_sub _ _ _))
    have hg := abs_le.mp (hu hp hl hf')
    unfold predicted
    rw [abs_le]
    constructor <;> nlinarith [show 0 ≤ 27648*H^2*p.d*recip D p.q by positivity,
      show 0 ≤ (12:ℝ)*(large D p.q).card*remainder p H T by positivity, mul_pos hc hr]
  · have hcr := coarse_rem hp hH ht hd hd' hbp hcp hf
    have hsc : 11264*H^2*p.d ≤ (45056*H^2/δ^2) * remainder p H T := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hcr (sq_nonneg H)]
    have hh' := predicted_bounds (D := D) hp hh hl.2
    have hrough := rough_upper hp hH hl.2 ht
    apply le_trans (b := C*remainder p H T)
    · unfold C
      rw [abs_le]
      constructor <;> nlinarith [hh'.1,hh'.2,show 0 ≤ (p.d:ℝ)*H^2 by positivity,
        Nat.cast_nonneg (α := ℝ) (patch B p).card]
    · apply le_add_of_nonneg_of_le (by positivity)
      gcongr; exact le_add_of_nonneg_right (by positivity)

def perm (r : Residue) : Residue := (r.2.1,r.2.2,r.1)

open Classical in
private lemma perm_packet (r : Residue) (hr : r ∈ packets D p) : perm r ∈ packets D (cycleP p) := by
  obtain ⟨h,ha,hb,hc,hd,he⟩ := mem_filter.mp hr
  obtain ⟨x,y,z⟩ := (show r.1 ∈ mods (modulus D) ∧ r.2.1 ∈ mods (modulus D) ∧
      r.2.2 ∈ mods (modulus D) by simpa only [mem_product] using h)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨y,mem_product.mpr ⟨z,x⟩⟩,?_,?_,?_,?_,hc⟩
  · dsimp [cycleP,perm]
    rw [add_comm,← add_assoc]; exact ha
  · dsimp [cycleP,perm]; rw [mul_comm,← mul_assoc]; exact hb
  · dsimp [cycleP,perm]; rw [mul_comm]; exact hd
  · dsimp [cycleP,perm]; rw [mul_comm]; exact he

private lemma packets_rot (D : ℕ) (p : Frame) : (packets D p).card = (packets D (cycleP
    p)).card := by
  have aux (p : Frame) : (packets D p).card ≤ (packets D (cycleP p)).card := by
    apply card_le_card_of_injOn perm
    · exact fun r => perm_packet r
    · exact (Function.LeftInverse.injective (show Function.LeftInverse
        (fun r => perm (perm r)) perm from fun _ => rfl)).injOn
  exact le_antisymm (aux p) ((aux _).trans (aux _))

noncomputable def gap (D : ℕ) (B : ℝ) (s : Spine) := |mass B s - predicted D B s.frame|

private lemma gap_rot (g : Good s) : gap D B s = gap D B (rot s) := by
  have he : mass B s = mass B (rot s) := le_antisymm (mass_rot_le g)
    ((mass_rot_le (rot_good g)).trans (mass_rot_le (rot_good (rot_good g))))
  rw [gap,gap,he,rot_frame]
  unfold predicted ratio
  rw [← packets_rot]; rfl

private lemma card_fits {R I J K L M N : ℝ} (hR : 0 < R) (hI : 0 < I) (hJ : 0 < J)
    (hK : 0 < K) (hL : 0 < L) (hM : 0 < M) (hN : 0 < N)
    (S : Finset Spine) (hs : ∀ s ∈ S, Fits R I J K L M N s) :
    (S.card:ℝ) ≤ 128 * (R * I * J * K * L * M * N) := by
  let U := seg R ×ˢ seg I ×ˢ seg J ×ˢ seg K ×ˢ seg L ×ˢ seg M ×ˢ seg N
  let f := fun s : Spine => (s.r,s.i,s.j,s.k,s.l,s.m,s.n)
  have h : S.card ≤ U.card := by
    apply card_le_card_of_injOn f
    · intro s hv; simpa only [f,U,mem_coe,mem_product,Fits] using hs s hv
    · intro s _ t _ he
      simp only [f,Prod.mk.injEq] at he
      obtain ⟨r,i,j,k,l,m,n⟩ := he
      exact Spine.ext r i j k l m n
  apply (Nat.cast_le.mpr h).trans
  simp only [U,card_product,Nat.cast_mul]
  apply le_trans (b := 2*R*(2*I*(2*J*(2*K*(2*L*(2*M*(2*N)))))) )
  · gcongr <;> apply seg_card <;> assumption
  exact le_of_eq (by ring)

noncomputable def allowance (ε C H Z A P : ℝ) (D : ℕ) :=
  128*ε + 49545216*H^2/D + (C+12*Z/Real.log 2)*
    ((128+5242880*H^2*Z^2)/A + 4096*H*P)

structure Quality (B H A P Z : ℝ) (s : Spine) : Prop where
  g : Good s
  d : (s.frame.d:ℝ) ≤ A^4
  l : level B s.frame ∈ Set.Icc 0 H
  p : aspect s.frame ≤ P
  q : Real.log (s.frame.q:ℝ) ≤ Z

def Effective (D : ℕ) (H ε η C : ℝ) : Prop :=
  ∀ {B T : ℝ} {p : Frame}, Valid p → level B p ∈ Set.Icc 0 H → 1 ≤ T → aspect p ≤ η →
    |((patch B p).card:ℝ) - predicted D B p| ≤ ε*p.d + 27648*H^2*p.d*recip D p.q +
      (C+12*(large D p.q).card)*remainder p H T

variable {R I J K L M N A H Z ε η C P : ℝ}

private lemma gap_first (hR : 0 < R) (hI : 0 < I) (hJ : 0 < J) (hK : 0 < K)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hA : 1 ≤ A) (hH : 1 ≤ H) (hZ : 1 ≤ Z)
    (hlog : 1 + Real.log (2 * L) ≤ Z) (hD : 0 < D) (he : 0 < ε) (hc : 0 < C)
    (hP : 0 ≤ P) (hη : P ≤ η) (eff : Effective D H ε η C) (S : Finset Spine)
    (hs : ∀ s ∈ S, First s ∧ Fits R I J K L M N s ∧ Quality B H A P Z s) :
    ∑ s ∈ S, gap D B s ≤ R*I*J*K*L*M*N*A^4 * allowance ε C H Z A P D := by
  let V := R*I*J*K*L*M*N
  have hv : 0 < V := by dsimp [V]; positivity
  have ha := zero_lt_one.trans_le hA
  have hh := zero_lt_one.trans_le hH
  have hz := zero_lt_one.trans_le hZ
  have hd := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hf : ∀ s ∈ S, Fits R I J K L M N s := fun s h => (hs s h).2.1
  have hcard : (S.card:ℝ) ≤ 128*V := card_fits hR hI hJ hK hL hM hN S hf
  have her : ∑ s ∈ S, err s.frame H (A^3) ≤ 5242880*V*H^2*Z^2 := by
    apply (total_err hR hI hJ hK hL hM hN ha hh hZ hlog S
      (fun s h => ⟨(hs s h).1,hf s h,(hs s h).2.2.d⟩)).trans
    exact le_of_eq (by unfold V;ring)
  have hrec : ∑ s ∈ S, recip D s.frame.q ≤ 1792*V/D := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<D)]
    exact (recip_block hR hI hJ hK hL hM hN hD S hf).trans_eq (by unfold V;ring)
  let W := C+12*Z/Real.log 2
  have hw : 0 ≤ W := by unfold W; positivity
  calc
    _ ≤ ∑ s ∈ S, (ε*A^4 + 27648*H^2*A^4*recip D s.frame.q +
          W*(A^3*(1+err s.frame H (A^3)) + 32*H*A^4*P)) := by
      apply sum_le_sum
      intro s h
      have g := (hs s h).2.2
      have hq := g.g.valid
      have hdn := hq.hd
      have ht := (one_le_pow₀ (n := 3) hA)
      apply (eff hq g.l ht (g.p.trans hη)).trans
      have hrec := recip_nn D s.frame.q
      have hd' := g.d
      have hor := g.p
      have had := aspect_pos hq
      have hcw : C+12*((large D s.frame.q).card:ℝ) ≤ W := by
        unfold W; rw [mul_div_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((large_card D hq.hq).trans (div_le_div_of_nonneg_right g.q hd.le)) (by norm_num))
      apply add_le_add
      · gcongr
      · apply mul_le_mul hcw _ (rem_pos hq hh (by positivity)).le hw
        unfold remainder; gcongr
    _ = S.card*(ε*A^4) + 27648*H^2*A^4*(∑ s ∈ S, recip D s.frame.q) +
          W*(A^3*(S.card + ∑ s ∈ S, err s.frame H (A^3)) + S.card*(32*H*A^4*P)) := by
      simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
      ring
    _ ≤ 128*V*(ε*A^4) + 27648*H^2*A^4*(1792*V/D) +
          W*(A^3*(128*V + 5242880*V*H^2*Z^2) + 128*V*(32*H*A^4*P)) := by gcongr
    _ = _ := by
      change _ = V*A^4*_
      unfold allowance W
      field_simp; ring

private lemma Quality.rotate (h : Quality B H A P Z s) : Quality B H A P Z (rot s) := by
  refine ⟨rot_good h.g,?_,?_,?_,?_⟩
  · rw [rot_frame]; exact h.d
  · rw [rot_frame]; exact h.l
  · rw [rot_frame]; dsimp [aspect,cycleP]
    rw [add_comm,← add_assoc]; exact h.p
  · rw [rot_frame]; exact h.q

open Classical in
private lemma sum_rot_gap {S : Finset Spine} (hg : ∀ s ∈ S, Good s) :
    ∑ s ∈ S, gap D B s = ∑ s ∈ S.image rot, gap D B s := by
  have hi : Function.Injective rot := Function.LeftInverse.injective
    (show Function.LeftInverse (fun s => rot (rot s)) rot from fun _ => rfl)
  rw [sum_image hi.injOn]
  exact sum_congr rfl fun s h => gap_rot (hg s h)

open Classical in
private lemma gap_shell (hR : 0 < R) (hI : 0 < I) (hJ : 0 < J) (hK : 0 < K)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hA : 1 ≤ A) (hH : 1 ≤ H) (hZ : 1 ≤ Z)
    (hl : 1 + Real.log (2 * L) ≤ Z) (hm : 1 + Real.log (2 * M) ≤ Z) (hn : 1 + Real.log (2 * N) ≤ Z)
    (hD : 0 < D) (he : 0 < ε) (hc : 0 < C) (hP : 0 ≤ P) (hη : P ≤ η) (eff : Effective D H ε η C)
    (S : Finset Spine) (hs : ∀ s ∈ S, Fits R I J K L M N s ∧ Quality B H A P Z s) :
    ∑ s ∈ S, gap D B s ≤ 3*(R*I*J*K*L*M*N*A^4) * allowance ε C H Z A P D := by
  let S₁ := S.filter First
  let S₂ := S.filter (fun s => First (rot s))
  let S₃ := S.filter (fun s => First (rot (rot s)))
  have hsub : S ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro s hs'
    have g := (hs s hs').2.g
    simp only [S₁,S₂,S₃,mem_union,mem_filter,hs',true_and,First,g,rot_good g,rot_good (rot_good g),
      rot_frame,cycleP]
    omega
  have h1 := gap_first hR hI hJ hK hL hM hN hA hH hZ hl hD he hc hP hη eff S₁
    (fun s h => ⟨(mem_filter.mp h).2,hs s (mem_filter.mp h).1⟩)
  have h2 := gap_first hR hJ hK hI hM hN hL hA hH hZ hm hD he hc hP hη eff (S₂.image rot) (B :=
      B) (by
    intro z hz
    obtain ⟨s,h,rfl⟩ := mem_image.mp hz
    obtain ⟨f,g⟩ := hs s (mem_filter.mp h).1
    exact ⟨(mem_filter.mp h).2,rot_fits f,g.rotate⟩)
  have h3 := gap_first hR hK hI hJ hN hL hM hA hH hZ hn hD he hc hP hη eff
    ((S₃.image rot).image rot) (B := B) (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      obtain ⟨s,h,rfl⟩ := mem_image.mp hw
      obtain ⟨f,g⟩ := hs s (mem_filter.mp h).1
      exact ⟨(mem_filter.mp h).2,rot_fits (rot_fits f),g.rotate.rotate⟩)
  have hg : ∀ s ∈ S₃, Good s := fun _ h => (hs _ (mem_filter.mp h).1).2.g
  have hg' : ∀ s ∈ S₃.image rot, Good s := by
    intro z hz; obtain ⟨s,h,rfl⟩ := mem_image.mp hz; exact rot_good (hg s h)
  rw [← sum_rot_gap (S := S₂) (fun _ h => (hs _ (mem_filter.mp h).1).2.g)] at h2
  rw [← sum_rot_gap hg',← sum_rot_gap hg] at h3
  have hnn : ∀ s, 0 ≤ gap D B s := fun _ => abs_nonneg _
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hnn s)).trans
  have hu (U V : Finset Spine) : ∑ s ∈ U ∪ V, gap D B s ≤
      ∑ s ∈ U, gap D B s + ∑ s ∈ V, gap D B s := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hnn _)
  apply (hu (S₁ ∪ S₂) S₃).trans
  apply (add_le_add ((hu S₁ S₂).trans (add_le_add h1 h2)) h3).trans
  exact le_of_eq (by ring)

private lemma gap_trunc {U : ℝ} (b : Block B R I J K L M Z A U) (hH : 1 ≤ H) (hB : 0 < B)
    (hD : 0 < D) (he : 0 < ε) (hc : 0 < C) (hP : 0 ≤ P) (hη : P ≤ η) (eff : Effective D H ε η C)
    (w : ℕ) (S : Finset Spine) (hs : ∀ s ∈ S, Local R I J K L M s ∧
      U / 2 ^ w < (s.n : ℝ) ∧ (s.n : ℝ) ≤ U ∧ Quality B H A P Z s) :
    (∑ s ∈ S, gap D B s) / B ≤ 288*w * allowance ε C H Z A P D := by
  have hu := b.u
  have hi : ∀ s ∈ S, ∃ n ∈ range w, s.n ∈ seg (U / 2^(n+1)) := by
    intro s h
    obtain ⟨_,hl,hh,q⟩ := hs s h
    have hn := q.g.hn
    have hn' := (show 0 < (s.n:ℝ) by positivity)
    obtain ⟨n,h1,h2⟩ := exists_nat_pow_near ((one_le_div hn').mpr hh) (by norm_num : (1:ℝ)<2)
    rw [div_lt_iff₀ (by positivity)] at hl
    rw [le_div_iff₀ hn'] at h1
    rw [div_lt_iff₀ hn'] at h2
    refine ⟨n,mem_range.mpr ?_,mem_seg.mpr ⟨?_,?_⟩⟩
    · by_contra! h
      have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) hn'.le
      linarith
    · rw [div_le_iff₀ (by positivity),mul_comm]; exact h2.le
    · rw [pow_succ,← mul_div_assoc,le_div_iff₀ (by positivity)]; linarith
  choose! f hf hf' using hi
  have heq : R*I*J*K*L*M*U*A^4 = 96*B := by
    rw [b.d]
    have hb := b.wt; unfold baseWeight at hb
    linear_combination 32*hb
  have hpos : 0 ≤ allowance ε C H Z A P D := by
    have ht := zero_lt_one.trans_le hH
    have hz := zero_lt_one.trans_le b.z
    have ha := zero_lt_one.trans_le b.a
    have hg := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold allowance; positivity
  rw [← sum_fiberwise_of_maps_to hf,div_le_iff₀ hB]
  calc
    _ ≤ ∑ _n ∈ range w, 3*(96*B)*allowance ε C H Z A P D := by
      apply sum_le_sum; intro n _
      have hn : 0 < U/2^(n+1) := by positivity
      have hn' : U/2^(n+1) ≤ U := div_le_self hu.le (one_le_pow₀ (by norm_num))
      have hlog := (add_le_add (le_refl (1:ℝ)) (Real.log_le_log (mul_pos (by norm_num) hn)
        (mul_le_mul_of_nonneg_left hn' (by norm_num : (0:ℝ)≤2)))).trans b.logU
      apply (gap_shell b.r b.i b.j b.k b.l b.m hn b.a hH b.z b.logL b.logM hlog hD he hc hP hη eff _
          ?_).trans
      · have hR := b.r
        have hI := b.i
        have hJ := b.j
        have hK := b.k
        have hL := b.l
        have hM := b.m
        rw [← heq]; gcongr
      · intro s hv
        obtain ⟨hv,eq⟩ := mem_filter.mp hv
        obtain ⟨⟨hr,hi,hj,hk,hl,hm⟩,_,_,h⟩ := hs s hv
        exact ⟨⟨hr,hi,hj,hk,hl,hm,eq ▸ hf' s hv⟩,h⟩
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];ring

noncomputable def zlog (B : ℝ) := 4*Real.log B

private lemma zlog_top : Tendsto zlog atTop atTop :=
  Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ)<4)

private lemma exp_kill {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun B => (zlog B)^n / Real.exp (a * Real.log B)) atTop (nhds 0) := by
  have t := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (Real.tendsto_log_atTop.const_mul_atTop ha)).const_mul ((4/a)^n)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards with B
  dsimp [Function.comp_apply,zlog]
  rw [Real.exp_neg,← mul_assoc,← mul_pow,show (4/a)*(a*Real.log B) = 4*Real.log B by field_simp,
    div_eq_mul_inv]

private lemma allowance_tendsto (hα : 0 < alpha x) (ε C H : ℝ) (D : ℕ) :
    Tendsto (fun B => allowance ε C H (zlog B) (growth B x) ((zlog B)⁻¹^2) D)
      atTop (nhds (128*ε+49545216*H^2/D)) := by
  have h := zlog_top.inv_tendsto_atTop
  have he : Tendsto (fun B => zlog B ^ 3 / growth B x) atTop (nhds 0) := by
    simpa [growth,div_mul_eq_mul_div] using exp_kill (show 0 < alpha x / 4 by positivity) 3
  have ht := (((h.const_mul C).add_const (12/Real.log 2)).mul
    (((((h.pow 2).const_mul 128).add_const (5242880 * H^2)).mul he).add
    (h.const_mul (4096*H)))).const_add (128*ε+49545216*H^2/D)
  simp only [mul_zero,zero_add,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
  apply ht.congr'
  filter_upwards [zlog_top.eventually (eventually_gt_atTop 0)] with B hb
  dsimp [allowance]
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hg : 0 < growth B x := Real.exp_pos _
  field_simp

private lemma eventual_ratio {a b : ℝ} (hab : a < b) (U V : ℝ) :
    ∀ᶠ B in atTop, ∀ y z : ℝ, 0 < y → 0 < z → Real.log y ≤ a * Real.log B + U →
      b * Real.log B - V ≤ Real.log z → y/z ≤ (zlog B)⁻¹^2 / 3 := by
  have h := (exp_kill (sub_pos.mpr hab) 2).const_mul (Real.exp (U+V)*3)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),zlog_top.eventually (eventually_gt_atTop
      0)]
    with B hb hz
  intro y z hy hz' h1 h2
  have he : y/z ≤ Real.exp (U+V) / Real.exp ((b-a)*Real.log B) := by
    rw [← Real.exp_sub,← Real.log_le_iff_le_exp (div_pos hy hz'),Real.log_div hy.ne' hz'.ne']
    linarith
  apply he.trans
  field_simp at hb ⊢
  linarith

open Classical in
private lemma aspect_small (hx : x ∈ chamber) (w : ℕ) :
    ∀ᶠ B in atTop, ∀ s ∈ bulkSet w B x, aspect s.frame ≤ (zlog B)⁻¹^2 := by
  let V := (6+(w:ℝ))*Real.log 2 - (Real.log 3+11*Real.log 2)
  have hx' := hx
  obtain ⟨_,_,h1,h2,h3⟩ := hx'
  filter_upwards [eventually_gt_atTop (1:ℝ),eventual_ratio h1 0 V,eventual_ratio h2 0 V,
    eventual_ratio h3 (2*(Real.log 3+11*Real.log 2)) V] with B hb he₁ he₂ he₃
  intro s hs
  obtain ⟨h,hw⟩ := mem_filter.mp hs
  have hu := cluster_free hb h
  obtain ⟨hs,hz⟩ := mem_filter.mp h
  have g := (mem_bases.mp hs).1
  have hp := g.valid
  have hn : (1:ℝ) ≤ s.n := by exact_mod_cast (show 1 ≤ s.n from g.hn)
  have h1 := Real.log_le_log (zero_lt_one.trans_le hn) hu
  have h2 := Real.log_le_log (div_pos (zero_lt_one.trans_le (hn.trans hu))
    (by positivity : 0 < (2:ℝ)^w)) hw.le
  rw [Real.log_div (by linarith) (by positivity),Real.log_pow,log_free hb] at h2
  rw [log_free hb] at h1
  have hbnd (i) := And.intro ((div_le_iff₀ (Real.log_pos hb)).mp (hz.1 i))
    ((le_div_iff₀ (Real.log_pos hb)).mp (hz.2 i))
  have hr := hbnd 0
  have hi := hbnd 1
  have hj := hbnd 2
  have hk := hbnd 3
  have hl := hbnd 4
  have hm := hbnd 5
  simp [coords] at hr hi hj hk hl hm
  obtain ⟨hR,hI,hJ,hK,hL,hM,hN,_,_,_,_⟩ := g
  have hq : qExp x * Real.log B - V ≤ Real.log s.frame.q := by
    simp only [Spine.frame,Int.cast_mul]
    repeat' rw [Real.log_mul (by positivity) (by positivity)]
    unfold qExp V; unfold lastExp at h2
    linarith only [hr,hi,hj,hk,hl,hm,h2]
  have hq' : 0 < (s.frame.q:ℝ) := by exact_mod_cast hp.hq
  have ha := he₁ _ _ (by exact_mod_cast hp.ha : (0:ℝ)<s.frame.a) hq' (by
    simp only [Spine.frame,Int.cast_mul,Int.cast_pow]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow];push_cast;linarith) hq
  have hb' := he₂ _ _ (by exact_mod_cast hp.hb : (0:ℝ)<s.frame.b) hq' (by
    simp only [Spine.frame,Int.cast_mul,Int.cast_pow]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow];push_cast;linarith) hq
  have hc := he₃ _ _ (by exact_mod_cast hp.hc : (0:ℝ)<s.frame.c) hq' (by
    simp only [Spine.frame,Int.cast_mul,Int.cast_pow]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow];push_cast;linarith) hq
  unfold aspect; rw [add_div,add_div];linarith

noncomputable def modelCount (w D : ℕ) (B : ℝ) (x : Space) :=
  (∑ s ∈ bulkSet w B x, predicted D B s.frame) / B

lemma compare_bulk (hx : x ∈ chamber) (w : ℕ) (hd : 0 < D) :
    ∀ ε > (0:ℝ), ∀ᶠ B in atTop,
      |bulk w B x - modelCount w D B x| < 288*w*(49545216*((2:ℝ)^w)^2/D) + ε := by
  intro ε he
  let H := (2:ℝ)^w
  have hh : 1 ≤ H := one_le_pow₀ (by norm_num)
  let e := ε/(1+288*(w:ℝ)*128)
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨η,C,hη,hc,eff⟩ := point_estimate hh he' D
  have hu := (allowance_tendsto (positive_alpha hx.1) e C H D).const_mul (288*(w:ℝ))
  have hu' : 288*(w:ℝ)*(128*e+49545216*H^2/D) < 288*w*(49545216*H^2/D) + ε := by
    have hee : e*(1+288*(w:ℝ)*128) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have hto := zlog_top.inv_tendsto_atTop.pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hto
  filter_upwards [eventually_ge_atTop (12288:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 1),
    aspect_small hx w, hto.eventually (gt_mem_nhds hη),hu.eventually (gt_mem_nhds hu')]
    with B hB hl ha hη' hh'
  have h : 1 < B := by linarith
  have h0 := zero_lt_one.trans h
  rcases (bulkSet w B x).eq_empty_or_nonempty with hS|⟨s,hs⟩
  · simp only [bulk,modelCount,hS,sum_empty,zero_div,sub_zero,abs_zero]; positivity
  have b := block_exists hB hl (mem_filter.mp hs).1
  apply lt_of_le_of_lt _ hh'
  unfold bulk modelCount
  rw [← sub_div,abs_div,abs_of_pos h0,← sum_sub_distrib]
  apply le_trans (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) h0.le)
  apply gap_trunc b hh h0 hd he' hc (by positivity) hη'.le eff w
  intro s hs
  obtain ⟨hs,hn⟩ := mem_filter.mp hs
  obtain ⟨hbase,hlocal⟩ := (in_cluster h).mp hs
  obtain ⟨g,hw⟩ := mem_bases.mp hbase
  have hq := g.valid.hq
  have hdn := g.valid.hd
  have hm := weight_mono g b.r b.i b.j b.k b.l b.m hlocal
  refine ⟨hlocal,hn,cluster_free h hs,g,hm.2.trans_eq b.d.symm,⟨by unfold level; positivity,?_⟩,
    ha s (mem_filter.mpr ⟨hs,hn⟩),?_⟩
  · have hH := zero_lt_one.trans_le hh
    have huv := (div_lt_iff₀ hH).mp hn
    have hw' := b.wt
    have hnn := b.r
    have hW := (mul_pos_iff_of_pos_right b.u).mp (hw'.symm ▸ mul_pos (by norm_num : (0:ℝ)<3) h0)
    have hle := mul_le_mul_of_nonneg_left huv.le hW.le
    rw [hw',← mul_assoc] at hle
    unfold level; rw [div_le_iff₀ (by positivity),mul_comm H,← Int.cast_mul]
    change B ≤ (s.weight:ℝ)*H
    exact le_trans (by linarith : B ≤ 3*B) (hle.trans (mul_le_mul_of_nonneg_right hm.1 hH.le))
  · have hle : s.frame.q ≤ s.weight := Int.le_of_dvd (mul_pos hdn hq) (dvd_mul_left _ _)
    have hu : (s.frame.q:ℝ) ≤ 3*B := le_trans (by exact_mod_cast hle) hw
    apply le_trans (Real.log_le_log (by positivity) hu)
    have h' := Real.log_le_log (by norm_num : (0:ℝ)<3) (by linarith : (3:ℝ) ≤ B)
    rw [Real.log_mul (by norm_num) h0.ne']; linarith

lemma approximation_limit {F : Space → ℝ → ℝ} {l : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, l ≤ c ∧ ∀ x ∈ chamber, ∀ᶠ B in atTop, |F x B - c| < ε) :
    ∃ c : ℝ, l ≤ c ∧ ∀ x ∈ chamber, Tendsto (F x) atTop (nhds c) := by
  choose c hcl hnear using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have h₀ : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (nhds
      0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let y : Space := fun _ => 1/12
  have hy : y ∈ chamber := by norm_num [y,chamber,lastExp,qExp]
  have hc : CauchySeq c := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h₀.eventually (gt_mem_nhds (half_pos he)))
    refine ⟨N,?_⟩
    intro i hi j hj
    obtain ⟨B,h1,h2⟩ := ((hnear i y hy).and (hnear j y hy)).exists
    rw [Real.dist_eq]
    apply (abs_sub_le (c i) (F y B) (c j)).trans_lt
    rw [abs_sub_comm (c i)]
    linarith [hN i hi,hN j hj]
  obtain ⟨C,hC⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨C,ge_of_tendsto hC (Eventually.of_forall hcl),?_⟩
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn,hc⟩ := ((h₀.eventually (gt_mem_nhds (half_pos he))).and
    (Metric.tendsto_nhds.mp hC _ (half_pos he))).exists
  filter_upwards [hnear n x hx] with B hb
  rw [Real.dist_eq] at hc ⊢
  exact (abs_sub_le (F x B) (c n) C).trans_lt (by linarith)

end Sieve
end Smooth
end Descent

end MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal
