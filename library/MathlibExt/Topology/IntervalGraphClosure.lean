/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compact limits of graphs and horizontal interpolation

Continuous real graphs over the unit interval can approach precisely the compact relations
with full projection and interval fibers. For such relations one can prescribe admissible
endpoint values and match all heights exactly in both directions, moving only the horizontal
coordinate. No monotonicity of the approximants is imposed.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ENNReal Topology

namespace MathlibExt.IntervalGraphs

private abbrev J := Icc (0 : ℝ) 1
private abbrev fiber (K : Set (ℝ × ℝ)) (x : ℝ) := {y | (x,y) ∈ K}
private abbrev slab (K : Set (ℝ × ℝ)) (a b : ℝ) := K ∩ Prod.fst ⁻¹' Icc a b
private abbrev heights (K : Set (ℝ × ℝ)) (a b : ℝ) := Prod.snd '' slab K a b

private lemma slab_interval {K : Set (ℝ × ℝ)} (hc : IsCompact K) {a b : ℝ}
    (cover : ∀ x ∈ Icc a b, (fiber K x).Nonempty) (conn : ∀ x ∈ Icc a b, (fiber K x).OrdConnected)
    {l h : ℝ} (hl : l ∈ heights K a b) (hh : h ∈ heights K a b) : Icc l h ⊆ heights K a b := by
  intro y hy; by_contra missing
  let L := Prod.fst '' (slab K a b ∩ Prod.snd ⁻¹' Iic y)
  let H := Prod.fst '' (slab K a b ∩ Prod.snd ⁻¹' Ici y)
  have cs : IsCompact (slab K a b) := hc.inter_right (isClosed_Icc.preimage continuous_fst)
  have cl : IsClosed L := ((cs.inter_right (isClosed_Iic.preimage continuous_snd)).image
    continuous_fst).isClosed
  have ch : IsClosed H := ((cs.inter_right (isClosed_Ici.preimage continuous_snd)).image
    continuous_fst).isClosed
  have union : Icc a b ⊆ L ∪ H := by
    intro x hx; obtain ⟨v,hv⟩ := cover x hx
    rcases le_total v y with le | le
    · exact Or.inl ⟨(x,v),⟨⟨hv,hx⟩,le⟩,rfl⟩
    · exact Or.inr ⟨(x,v),⟨⟨hv,hx⟩,le⟩,rfl⟩
  have dis : Icc a b ∩ (L ∩ H) = ∅ := by
    apply eq_empty_of_forall_notMem; rintro x ⟨hx, ⟨⟨u,v⟩,⟨⟨hv,_⟩,vy⟩,rfl⟩,
      ⟨⟨t,w⟩,⟨⟨hw,_⟩,yw⟩,te⟩⟩
    change t = u at te; subst t
    exact missing ⟨(u,y), ⟨(conn u hx).out (show v ∈ fiber K u from hv) hw ⟨vy,yw⟩, hx⟩, rfl⟩
  obtain ⟨⟨xl,_⟩,⟨kl,il⟩,rfl⟩ := hl; obtain ⟨⟨xh,_⟩,⟨kh,ih⟩,rfl⟩ := hh
  have ol : xl ∈ L := ⟨_,⟨⟨kl,il⟩,hy.1⟩,rfl⟩
  have oh : xh ∈ H := ⟨_,⟨⟨kh,ih⟩,hy.2⟩,rfl⟩
  have dichotomy := isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc
    L H cl ch union dis
  rcases dichotomy with h | h
  · exact (notMem_empty xh) (dis ▸ (show xh ∈ Icc a b ∩ (L ∩ H) from ⟨ih,h ih,oh⟩))
  · exact (notMem_empty xl) (dis ▸ (show xl ∈ Icc a b ∩ (L ∩ H) from ⟨il,ol,h il⟩))

private lemma interpolate {a b lo hi A B : ℝ} (ab : a < b) (ha : A ∈ Icc lo hi)
    (hb : B ∈ Icc lo hi) : ∃ f : ℝ → ℝ, Continuous f ∧ f a = A ∧ f b = B ∧
      f '' Icc a b = Icc lo hi := by
  let hat (t : ℝ) := max 0 (1-|t|)
  let H (t : ℝ) := hat t*A + hat (t-1)*lo + hat (t-2)*hi + hat (t-3)*B
  let f (x : ℝ) := max lo (min hi (H (3*(x-a)/(b-a))))
  have cf : Continuous f := by dsimp [f,H,hat]; fun_prop
  have L := ha.1.trans ha.2
  have knot (i : ℝ) : f (a+i*(b-a)/3) = max lo (min hi (H i)) := by
    dsimp only [f]; congr 3; field_simp [sub_ne_zero.mpr ab.ne']; ring
  have fa := knot 0; have fb := knot 3; have f1 := knot 1; have f2 := knot 2
  norm_num [H,hat,min_eq_right ha.2,max_eq_right ha.1] at fa
  norm_num [H,hat,min_eq_right hb.2,max_eq_right hb.1] at fb
  norm_num [H,hat,min_eq_right L] at f1
  norm_num [H,hat,max_eq_right L] at f2
  have e : a+3*(b-a)/3=b := by ring
  refine ⟨f,cf,fa,by convert fb using 2,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact ⟨le_max_left .., max_le L (min_le_left ..)⟩
  · have m₁ : a+(b-a)/3 ∈ Icc a b := ⟨by linarith, by linarith⟩
    have m₂ : a+2*(b-a)/3 ∈ Icc a b := ⟨by linarith, by linarith⟩
    have iv := isPreconnected_Icc.intermediate_value m₁ m₂ cf.continuousOn
    rwa [f1,f2] at iv

private abbrev Tracks (K : Set (ℝ × ℝ)) (a b r : ℝ) (f : ℝ → ℝ) :=
  (∀ x ∈ Icc a b, ∃ t ∈ Icc a b, (t,f x) ∈ K ∧ dist x t ≤ r) ∧
    ∀ x ∈ Icc a b, ∀ y, (x,y) ∈ K → ∃ t ∈ Icc a b, f t = y ∧ dist x t ≤ r

private lemma dyadic {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (full : ∀ x ∈ J, (fiber K x).Nonempty) (conn : ∀ x ∈ J, (fiber K x).OrdConnected)
    (n : ℕ) {a b A B : ℝ} (ab : a < b) (sub : Icc a b ⊆ J) (ha : (a, A) ∈ K) (hb : (b, B) ∈ K) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f a = A ∧ f b = B ∧ Tracks K a b ((b-a)/2^n) f := by
  induction n generalizing a b A B with
  | zero =>
    have cs : IsCompact (heights K a b) :=
      (hc.inter_right (isClosed_Icc.preimage continuous_fst)).image continuous_snd
    have hA : A ∈ heights K a b := ⟨(a,A),⟨ha,left_mem_Icc.mpr ab.le⟩,rfl⟩
    have hB : B ∈ heights K a b := ⟨(b,B),⟨hb,right_mem_Icc.mpr ab.le⟩,rfl⟩
    obtain ⟨l,hl,least⟩ := cs.exists_isMinOn ⟨_,hA⟩ continuous_id.continuousOn
    obtain ⟨h,hh,greatest⟩ := cs.exists_isMaxOn ⟨_,hA⟩ continuous_id.continuousOn
    have range : heights K a b = Icc l h := Subset.antisymm (fun z hz ↦ ⟨least hz,greatest hz⟩)
      (slab_interval hc (fun x hx ↦ full x (sub hx)) (fun x hx ↦ conn x (sub hx)) hl hh)
    obtain ⟨f,cf,fa,fb,im⟩ := interpolate ab (range ▸ hA) (range ▸ hB)
    have width {x t : ℝ} (hx : x ∈ Icc a b) (ht : t ∈ Icc a b) : dist x t ≤ (b-a)/2^0 := by
      rw [Real.dist_eq,abs_le]; constructor <;> simp <;> linarith [hx.1,hx.2,ht.1,ht.2]
    refine ⟨f,cf,fa,fb,fun x hx ↦ ?_,fun x hx y hy ↦ ?_⟩
    · have hit := mem_image_of_mem f hx; rw [im, ← range] at hit
      obtain ⟨⟨t,z⟩,⟨kt,it⟩,eq⟩ := hit; exact ⟨t,it,eq ▸ kt,width hx it⟩
    · have hit : y ∈ heights K a b := ⟨(x,y),⟨hy,hx⟩,rfl⟩
      rw [range, ← im] at hit; obtain ⟨t,it,eq⟩ := hit; exact ⟨t,it,eq,width hx it⟩
  | succ n ih =>
    let c := (a+b)/2
    have ac : a < c := by dsimp [c]; linarith
    have cb : c < b := by dsimp [c]; linarith
    have lc : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl cb.le
    have rc : Icc c b ⊆ Icc a b := Icc_subset_Icc ac.le le_rfl
    obtain ⟨v,hv⟩ := full c (sub ⟨ac.le,cb.le⟩)
    obtain ⟨l,cl,la,le,pl,ql⟩ := ih ac (lc.trans sub) ha hv
    obtain ⟨r,cr,re,rb,pr,qr⟩ := ih cb (rc.trans sub) hv hb
    let f (t : ℝ) := if t ≤ c then l t else r t
    have cf : Continuous f := cl.if_le cr continuous_id continuous_const
      (fun _ eq ↦ eq ▸ le.trans re.symm)
    have left {t : ℝ} (ht : t ≤ c) : f t = l t := ite_eq_left ht
    have right {t : ℝ} (ht : c ≤ t) : f t = r t := by
      rcases ht.eq_or_lt with rfl | h
      · exact (left le_rfl).trans (le.trans re.symm)
      · exact ite_eq_right h.not_ge
    have el : (c-a)/2^n = (b-a)/2^(n+1) := by dsimp [c]; rw [pow_succ]; ring
    have er : (b-c)/2^n = (b-a)/2^(n+1) := by dsimp [c]; rw [pow_succ]; ring
    refine ⟨f,cf,(left ac.le).trans la,(right cb.le).trans rb,fun x hx ↦ ?_,fun x hx y hy ↦ ?_⟩
    · rcases le_total x c with h | h
      · obtain ⟨t,it,kt,dt⟩ := pl x ⟨hx.1,h⟩; exact ⟨t,lc it,left h ▸ kt,el ▸ dt⟩
      · obtain ⟨t,it,kt,dt⟩ := pr x ⟨h,hx.2⟩; exact ⟨t,rc it,right h ▸ kt,er ▸ dt⟩
    · rcases le_total x c with h | h
      · obtain ⟨t,it,et,dt⟩ := ql x ⟨hx.1,h⟩ y hy
        exact ⟨t,lc it,(left it.2).trans et,el ▸ dt⟩
      · obtain ⟨t,it,et,dt⟩ := qr x ⟨h,hx.2⟩ y hy
        exact ⟨t,rc it,(right it.1).trans et,er ▸ dt⟩

/-- **Approximating compact interval-fiber relations by graphs without moving any height.**
Let $K \subseteq \mathbb R^2$ be compact, and suppose that for each $x \in [0,1]$ the vertical
section $\{y : (x,y) \in K\}$ is nonempty and contains every height between any two of its
heights (a single point counts). Let $\varepsilon > 0$ and let $(0,A) \in K$ and $(1,B) \in K$.
Then there is a continuous $f : \mathbb R \to \mathbb R$ with $f(0) = A$ and $f(1) = B$ such
that each $x \in [0,1]$ has some $t \in [0,1]$ with $(t, f(x)) \in K$ and $|x - t| < \varepsilon$,
and each $(x,y) \in K$ with $x \in [0,1]$ has some $t \in [0,1]$ with $f(t) = y$ and
$|x - t| < \varepsilon$.

Source: proved here. -/
theorem horizontal_interpolation (K : Set (ℝ × ℝ)) (hc : IsCompact K)
    (full : ∀ x ∈ Icc (0 : ℝ) 1, ∃ y, (x, y) ∈ K)
    (conn : ∀ x ∈ Icc (0 : ℝ) 1, Set.OrdConnected {y | (x, y) ∈ K})
    {A B : ℝ} (ha : (0, A) ∈ K) (hb : (1, B) ∈ K) {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = A ∧ f 1 = B ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, (t, f x) ∈ K ∧ dist x t < ε) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, (x, y) ∈ K → ∃ t ∈ Icc (0 : ℝ) 1, f t = y ∧ dist x t < ε := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const he).exists
  obtain ⟨f,cf,a,b,P,Q⟩ := dyadic hc full conn n zero_lt_one (fun _ h ↦ h) ha hb
  have lt : (1-0:ℝ)/2^n < ε := by simpa [div_pow] using hn
  refine ⟨f,cf,a,b,fun x hx ↦ ?_,fun x hx y hy ↦ ?_⟩
  · obtain ⟨t,ht,kt,dt⟩ := P x hx; exact ⟨t,ht,kt,dt.trans_lt lt⟩
  · obtain ⟨t,ht,et,dt⟩ := Q x hx y hy; exact ⟨t,ht,et,dt.trans_lt lt⟩

private abbrev graphOn (f : ℝ → ℝ) := (fun t ↦ (t, f t)) '' J

private lemma near_graphs {K : Set (ℝ × ℝ)} {f : ℕ → ℝ → ℝ}
    (lim : Tendsto (fun n ↦ hausdorffEDist (graphOn (f n)) K) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) : ∃ n,
      (∀ t ∈ J, ∃ z ∈ K, dist t z.1 < δ ∧ dist (f n t) z.2 < δ) ∧
      ∀ z ∈ K, ∃ t ∈ J, dist z.1 t < δ ∧ dist z.2 (f n t) < δ := by
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const (ENNReal.ofReal_pos.mpr hd)).exists
  refine ⟨n, fun t ht ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨z,hz,d⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_image_of_mem _ ht) hn
    exact ⟨z,hz,max_lt_iff.mp (edist_lt_ofReal.mp d)⟩
  · rw [hausdorffEDist_comm] at hn
    obtain ⟨_,⟨t,ht,rfl⟩,d⟩ := exists_edist_lt_of_hausdorffEDist_lt hz hn
    exact ⟨t,ht,max_lt_iff.mp (edist_lt_ofReal.mp d)⟩

/-- **Hausdorff limits of continuous real graphs have exactly the nonempty interval fibers.**
For a compact set $K\subseteq[0,1]\times\mathbb R$, there is a sequence of continuous real
functions whose graphs over $[0,1]$ converge to $K$ in Hausdorff distance exactly when each
vertical fiber is nonempty and contains every height between any two of its heights. The
product distance is the maximum of the two coordinate distances. Neither monotonicity of
the functions nor single-valuedness of the limiting relation is required.

Source: proved here. -/
theorem hausdorff_limit_iff (K : Set (ℝ × ℝ)) (hc : IsCompact K)
    (strip : ∀ z ∈ K, z.1 ∈ Icc (0 : ℝ) 1) :
    (∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧
      Tendsto (fun n ↦ hausdorffEDist ((fun t ↦ (t, f n t)) '' Icc (0 : ℝ) 1) K) atTop (𝓝 0)) ↔
    ∀ x ∈ Icc (0 : ℝ) 1, (∃ y, (x, y) ∈ K) ∧ Set.OrdConnected {y | (x, y) ∈ K} := by
  constructor
  · rintro ⟨f,cf,lim⟩ x hx
    constructor
    · have closed := (hc.image continuous_fst).isClosed
      have mem : x ∈ Prod.fst '' K := by
        rw [← closed.closure_eq]; apply Metric.mem_closure_iff.mpr; intro ε he
        obtain ⟨n,h,_⟩ := near_graphs lim he; obtain ⟨z,hz,ds,_⟩ := h x hx
        exact ⟨_, mem_image_of_mem _ hz, ds⟩
      obtain ⟨⟨_,y⟩,hz,rfl⟩ := mem; exact ⟨y,hz⟩
    · constructor; intro l hl h hh y hy
      rcases hy.1.eq_or_lt with eq | yl
      · exact eq ▸ hl
      rcases hy.2.eq_or_lt with eq | yh
      · exact eq.symm ▸ hh
      change (x,y) ∈ K; rw [← hc.isClosed.closure_eq]; apply Metric.mem_closure_iff.mpr
      intro ε he; let δ := min (ε/3) (min (y-l) (h-y))
      have pos : 0 < δ := lt_min (by positivity) (lt_min (sub_pos.mpr yl) (sub_pos.mpr yh))
      have width : δ ≤ ε/3 := min_le_left ..
      have dl : δ ≤ y-l := (min_le_right ..).trans (min_le_left ..)
      have dh : δ ≤ h-y := (min_le_right ..).trans (min_le_right ..)
      obtain ⟨n,back,hit⟩ := near_graphs lim pos
      obtain ⟨s,hs,xs,vlo⟩ := hit (x,l) hl
      obtain ⟨t,ht,xt,vhi⟩ := hit (x,h) hh
      change dist l (f n s) < δ at vlo; change dist h (f n t) < δ at vhi
      have fl := abs_lt.mp vlo; have fh := abs_lt.mp vhi
      obtain ⟨u,hu,eq⟩ := isPreconnected_uIcc.intermediate_value (a := s) (b := t) left_mem_uIcc
        right_mem_uIcc (cf n).continuousOn (show y ∈ Icc (f n s) (f n t) from
          ⟨by linarith [fl.1],by linarith [fh.2]⟩)
      obtain ⟨z,hz,uz,yz⟩ := back u (uIcc_subset_Icc hs ht hu)
      rw [eq] at yz
      have xu : dist x u ≤ δ := by
        have s' := abs_lt.mp (show |x-s| < δ from xs); have t' := abs_lt.mp (show |x-t| < δ from xt)
        rw [Real.dist_eq,abs_le]; rcases mem_uIcc.mp hu with hu | hu <;> constructor <;>
          linarith [hu.1,hu.2,s'.1,s'.2,t'.1,t'.2]
      exact ⟨z,hz,max_lt (by linarith [dist_triangle x u z.1]) (by linarith)⟩
  · intro H
    obtain ⟨A,ha⟩ := (H 0 (by norm_num)).1; obtain ⟨B,hb⟩ := (H 1 (by norm_num)).1
    let r (n : ℕ) : ℝ := 1 / (n+1)
    have pos n : 0 < r n := by dsimp [r]; positivity
    choose f cf _ _ back hit using fun n ↦ horizontal_interpolation K hc (fun x hx ↦ (H x hx).1)
      (fun x hx ↦ (H x hx).2) ha hb (pos n)
    have bounds n : hausdorffEDist (graphOn (f n)) K ≤ ENNReal.ofReal (r n) := by
      apply hausdorffEDist_le_of_mem_edist
      · rintro _ ⟨x,hx,rfl⟩; obtain ⟨t,_,hz,dt⟩ := back n x hx
        exact ⟨_,hz,(edist_le_ofReal (pos n).le).mpr (max_le dt.le (by simp [(pos n).le]))⟩
      · rintro ⟨x,y⟩ hz; obtain ⟨t,ht,eq,dt⟩ := hit n x (strip _ hz) y hz
        refine ⟨_, mem_image_of_mem (fun t ↦ (t,f n t)) ht, (edist_le_ofReal (pos n).le).mpr ?_⟩
        rw [Prod.dist_eq]; simp [eq,dt.le]
    refine ⟨f,cf,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ zero_le) bounds⟩
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end MathlibExt.IntervalGraphs
