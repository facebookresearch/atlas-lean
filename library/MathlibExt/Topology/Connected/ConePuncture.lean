/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.TopCat.MappingCone
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Ordinary and path cuts in a punctured cone -/

public noncomputable section

open CategoryTheory MonoidalCategory Set Function Topology TopologicalSpace

namespace ConePuncture

universe u
variable (X : TopCat.{u})
local notation "J" => unitInterval
local notation "pt(" a "," t ")" => TopCat.coneCylinder X (a, Homeomorph.symm TopCat.I.homeomorph t)
local notation "tip" => TopCat.coneBase X
local notation "apex" => TopCat.conePoint X PUnit.unit
local notation "ht" => TopCat.I.homeomorph ∘ TopCat.coneHeight X
local notation "off(" p ")" => Set.compl (singleton p)

private lemma height (a : X) (s : J) : ht (pt(a,s)) = s := by
  exact (congrArg TopCat.I.homeomorph (TopCat.coneHeight_coneCylinder_apply X
    (a,TopCat.I.homeomorph.symm s))).trans (TopCat.I.homeomorph.{u}.apply_symm_apply s)
private lemma at_one (a : X) : pt(a,(1 : J)) = apex :=
  TopCat.coneCylinder_eq_conePoint_of_snd_eq_one X _ rfl
private lemma at_zero (a : X) : pt(a,(0 : J)) = tip a := rfl
private lemma high : ht apex = 1 :=
  (congrArg TopCat.I.homeomorph (TopCat.coneHeight_conePoint_apply X)).trans
    TopCat.I.homeomorph_one.{u}
private lemma cont_h : Continuous ht :=
  TopCat.I.homeomorph.continuous.comp (TopCat.coneHeight X).hom.continuous
private lemma qcont : Continuous (fun p : X × J ↦ pt(p.1,p.2)) :=
  (TopCat.coneCylinder X).hom.continuous.comp
    (continuous_fst.prodMk (TopCat.I.homeomorph.symm.continuous.comp continuous_snd))
private lemma eq_pt {a b : X} {s t : J} (h : pt(a,s) = pt(b,t)) (ht' : t ≠ 1) : a = b ∧ s = t := by
  obtain e | ⟨_,et⟩ := TopCat.coneCylinder_eq_or X _ _ h
  · exact ⟨congrArg Prod.fst e,TopCat.I.homeomorph.symm.injective (congrArg Prod.snd e)⟩
  · exact (ht' (by simpa using congrArg TopCat.I.homeomorph et)).elim
private lemma quot [Nonempty X] : IsQuotientMap (fun p : X × J ↦ pt(p.1,p.2)) :=
  (TopCat.coneCylinder_isQuotientMap X).comp
    ((Homeomorph.refl X).prodCongr TopCat.I.homeomorph.symm).isQuotientMap

/-- **The cone with its apex removed is a half-open cylinder.**

For a space $X$, removing the apex from its cone gives a space homeomorphic to
$X\times[0,1)$. The comparison sends $(x,s)$ to the cylinder point with label $x$ and height
$s$. Height one, not height zero, is collapsed here.

Source: Follows A. Hatcher, *Algebraic Topology*, Chapter 0, “Operations on Spaces”, p. 9,
for the cone construction with the interval coordinate reversed. The off-apex coordinates
for the Cantor fan are described in D. Bartošová and A. Kwiatkowska,
[*Lelek fan from a projective Fraïssé limit*](https://arxiv.org/pdf/1312.7514), §1.1, pp. 1–2. -/
theorem apex_chart : ∃ e : (X × Iio (1 : J)) ≃ₜ off(apex),
    ∀ a s, (e (a,s)).val = pt(a,s.val) := by
  rcases isEmpty_or_nonempty X with h | h
  · have : IsEmpty off(apex) := ⟨fun z ↦ z.prop (TopCat.cone_eq_conePoint_of_isEmpty X z.val)⟩
    exact ⟨(Equiv.equivOfIsEmpty _ _).toHomeomorphOfContinuousOpen (continuous_of_const
      (fun x ↦ isEmptyElim x)) (fun _ _ ↦ isOpen_discrete _),fun a ↦ isEmptyElim a⟩
  let q := fun p : X × J ↦ pt(p.1,p.2); let U := off(apex)
  have iff' (p : X × J) : q p ∈ U ↔ p.2 < 1 := by
    change q p ≠ apex ↔ _; rw [lt_iff_le_and_ne, and_iff_right (show p.2 ≤ 1 from le_top)]
    constructor
    · intro h e; exact h (by rcases p with ⟨a,s⟩; change s = 1 at e; subst s; exact at_one X a)
    · intro h e; exact h ((height X ..).symm.trans ((congrArg ht e).trans (high X)))
  have op : IsOpen U := by
    apply (show IsQuotientMap q from quot X).isOpen_preimage.mp
    rw [show q ⁻¹' U = {p | p.2 < 1} from Set.ext iff']
    exact isOpen_Iio.preimage continuous_snd
  let E : (X × Iio (1 : J)) ≃ₜ (q ⁻¹' U) :=
    { toFun := fun p ↦ ⟨(p.1,p.2.val),(iff' _).mpr p.2.prop⟩
      invFun := fun p ↦ (p.val.1,⟨p.val.2,(iff' _).mp p.prop⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  have qr := (quot X).restrictPreimage_isOpen op
  have inj : Injective (U.restrictPreimage q) := by
    intro p r e; apply Subtype.ext
    have he := eq_pt X (congrArg Subtype.val e) ((iff' _).mp r.prop).ne
    exact Prod.ext he.1 he.2
  exact ⟨E.trans ((isHomeomorph_iff_isQuotientMap_injective.mpr ⟨qr,inj⟩).homeomorph _),
    fun _ _ ↦ rfl⟩

private lemma vertical (a : X) {s r : J} (h : s ≤ r) :
    JoinedIn ((fun u : J ↦ pt(a,u)) '' Icc s r) (pt(a,s)) (pt(a,r)) := by
  let g := fun t : J ↦ Icc.convexComb s r t
  have c : Continuous (fun u : J ↦ pt(a,u)) :=
    (qcont X).comp (continuous_const.prodMk continuous_id)
  exact ⟨⟨⟨fun t ↦ pt(a,g t),c.comp (Icc.continuous_convexComb ..)⟩,by simp [g],by simp [g]⟩,
    fun t ↦ ⟨g t,⟨Icc.le_convexComb h t,Icc.convexComb_le h t⟩,rfl⟩⟩

private lemma to_apex (a b : X) (t r : J) (ht' : t ≠ 1) (ok : b ≠ a ∨ t < r) :
    JoinedIn off(pt(a,t)) (pt(b,r)) apex := by
  rw [← at_one X b]; apply (vertical X b (s := r) (r := 1) le_top).mono
  rintro _ ⟨u,hu,rfl⟩ e; obtain ⟨ba,ut⟩ := eq_pt X e ht'; rcases ok with h | h
  · exact h ba
  · exact (hu.1.trans_eq ut).not_gt h

local notation "outer(" a "," t ")" => Set.image (fun s : J ↦ pt(a,s)) (Set.Iio t)
local notation "rest(" a "," t ")" => Set.diff (off(pt(a,t))) (outer(a,t))

private lemma in_rest (a b : X) (t r : J) (ht' : t < 1) :
    pt(b,r) ∈ rest(a,t) ↔ b ≠ a ∨ t < r := by
  constructor
  · rintro ⟨surv,notout⟩; by_cases ba : b = a; swap; · exact Or.inl ba
    subst b; right; rcases lt_trichotomy r t with lt | eq | gt
    · exact False.elim (notout ⟨r,lt,rfl⟩)
    · exact False.elim (surv (congrArg (fun s : J ↦ pt(a,s)) eq))
    · exact gt
  · intro ok; refine ⟨?_,?_⟩
    · intro e; obtain ⟨ba,rt⟩ := eq_pt X e ht'.ne; exact ok.elim (· ba) (fun h ↦ h.ne rt.symm)
    · rintro ⟨s,hs,e⟩; obtain ⟨ba,rs⟩ := eq_pt X e.symm ((show s < t from hs).trans ht').ne
      exact ok.elim (· ba) (fun h ↦ (rs ▸ h).not_gt hs)

private lemma parts (a : X) (t : J) (lo : 0 < t) (hi : t < 1) :
    IsPathConnected outer(a,t) ∧ IsPathConnected rest(a,t) := by
  have : Nonempty X := ⟨a⟩
  refine ⟨⟨tip a,⟨0,lo,at_zero X a⟩,?_⟩,⟨apex,?_,?_⟩⟩
  · rintro _ ⟨r,hr,rfl⟩; rw [← at_zero X a]
    exact (vertical X a (s := 0) (r := r) bot_le).mono (image_mono fun _ h ↦ h.2.trans_lt hr)
  · rw [← at_one X a]; exact (in_rest X a a t 1 hi).mpr (Or.inr hi)
  · intro z hz; obtain ⟨⟨b,r⟩,rfl⟩ := (quot X).surjective z
    have ok := (in_rest X a b t r hi).mp hz; rw [← at_one X b]; apply JoinedIn.symm
    apply (vertical X b (s := r) (r := 1) le_top).mono
    rintro _ ⟨s,hs,rfl⟩; exact (in_rest X a b t s hi).mpr (ok.imp_right (·.trans_le hs.1))

private lemma detour (a : X) (t : J) (lo : 0 < t) (hi : t < 1) :
    JoinedIn off(pt(a,t)) (tip a) apex ↔ ∃ b : X, b ≠ a ∧ Joined a b := by
  have : Nonempty X := ⟨a⟩
  constructor
  · rintro ⟨p,hp⟩
    let H (s : J) := ht (p s); have cH : Continuous H := (cont_h X).comp p.continuous
    have h0 : H 0 = 0 := by change ht (p 0) = _; rw [p.source,← at_zero X a,height]
    have h1 : H 1 = 1 := by change ht (p 1) = _; rw [p.target,high]
    let T := H ⁻¹' {t}; have closed : IsClosed T := isClosed_singleton.preimage cH
    have hits {s : J} (hs : t ≤ H s) : ∃ v ∈ Icc 0 s, H v = t :=
      intermediate_value_Icc (show (0 : J) ≤ s from bot_le) cH.continuousOn
        ⟨by rw [h0]; exact lo.le,hs⟩
    obtain ⟨r,minr⟩ := closed.isCompact.exists_isLeast (by
      obtain ⟨v,_,hv⟩ := hits (h1 ▸ hi.le); exact ⟨v,hv⟩)
    have hr : H r = t := minr.1
    have avoid (s : J) (hs : s ≤ r) : p s ≠ apex := by
      intro e; have top : H s = 1 := (congrArg ht e).trans (high X)
      obtain ⟨v,hv,hit⟩ := hits (top ▸ hi.le)
      have eq : s = r := hs.antisymm ((minr.2 hit).trans hv.2)
      exact hi.ne ((eq ▸ hr).symm.trans top)
    obtain ⟨e,mark⟩ := apex_chart X
    let g (s : J) : off(apex) := ⟨p (Icc.convexComb 0 r s),avoid _ (Icc.convexComb_le bot_le s)⟩
    let label (s : J) : X := (e.symm (g s)).1
    have cl : Continuous label := continuous_fst.comp (e.symm.continuous.comp
      ((p.continuous.comp (Icc.continuous_convexComb ..)).subtype_mk _))
    have rep (s : J) : pt(label s,(e.symm (g s)).2.val) = (g s).val :=
      (mark _ _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
    have g0 : (g 0).val = pt(a,(0 : J)) := by simp [g,p.source,at_zero]
    have g1 : (g 1).val = p r := by simp [g]
    have start : label 0 = a := (eq_pt X ((rep 0).trans g0) zero_ne_one).1
    refine ⟨label 1,?_,⟨⟨⟨label,cl⟩,start,rfl⟩⟩⟩
    intro bad; have eq := (rep 1).trans g1
    have rt : (e.symm (g 1)).2.val = t := (height X ..).symm.trans ((congrArg ht eq).trans hr)
    rw [bad,rt] at eq; exact hp r eq.symm
  · rintro ⟨b,ne,p⟩
    refine (JoinedIn.trans (y := tip b) ?_ (at_zero X b ▸ to_apex X a b t 0 hi.ne (Or.inl ne)))
    obtain ⟨p⟩ := p; refine ⟨p.map (TopCat.coneBase X).hom.continuous,fun s e ↦ ?_⟩
    have bad := (eq_pt X (s := 0) (a := p s) e hi.ne).2; exact lo.ne bad

/-- **Path cuts at interior points of a cone.**

Remove the point of label $a$ and height $0<t<1$ from a cone whose apex has height one.
Its complement is path connected exactly when the path component of $a$ in the base contains
a point different from $a$. Otherwise there are precisely two path components: the segment
of the $a$-arm at heights below $t$, and the rest of the complement, containing the apex.
The base need not be compact or Hausdorff.

Source: Deletion test derived here. The cone construction follows A. Hatcher, *Algebraic
Topology*, Chapter 0, p. 9, with the interval coordinate reversed. -/
theorem interior_paths (a : X) (t : J) (lo : 0 < t) (hi : t < 1) :
    (IsPathConnected off(pt(a,t)) ↔ ∃ b : X, b ≠ a ∧ Joined a b) ∧
    ((∀ b : X, Joined a b → b = a) → pathComponentIn off(pt(a,t)) (tip a) = outer(a,t) ∧
      pathComponentIn off(pt(a,t)) apex = rest(a,t)) := by
  let O := outer(a,t); let R := rest(a,t); let D := off(pt(a,t))
  obtain ⟨pO,pR⟩ := parts X a t lo hi
  have oSub : O ⊆ D := by rintro _ ⟨s,hs,rfl⟩ h; exact (show s < t from hs).ne (eq_pt X h hi.ne).2
  have rSub : R ⊆ D := sdiff_subset
  have base : tip a ∈ O := ⟨0,lo,at_zero X a⟩
  have top : apex ∈ R := at_one X a ▸ (in_rest X a a t 1 hi).mpr (Or.inr hi)
  have cov (z) (hz : z ∈ D) : z ∈ O ∨ z ∈ R := or_iff_not_imp_left.mpr fun ho ↦ ⟨hz,ho⟩
  have jo {z} (hz : z ∈ O) := (pO.joinedIn _ base _ hz).mono oSub
  have jr {z} (hz : z ∈ R) := (pR.joinedIn _ top _ hz).mono rSub
  constructor
  · refine ⟨fun h ↦ (detour X a t lo hi).mp (h.joinedIn _ (oSub base) _ (rSub top)),fun b ↦ ?_⟩
    have link := (detour X a t lo hi).mpr b
    exact ⟨tip a,oSub base,fun z hz ↦ (cov z hz).elim jo (fun h ↦ link.trans (jr h))⟩
  · intro one; have no : ¬ JoinedIn D (tip a) apex := fun h ↦ by
      obtain ⟨b,nb,j⟩ := (detour X a t lo hi).mp h; exact nb (one b j)
    constructor
    · ext z; constructor
      · intro h; exact (cov z h.target_mem).resolve_right (fun hr ↦ no (h.trans (jr hr).symm))
      · exact jo
    · ext z; constructor
      · intro h; exact (cov z h.target_mem).resolve_left (fun ho ↦ no ((jo ho).trans h.symm))
      · exact jr

private lemma dense_rest (a : X) (t : J) (hi : t < 1) (h : ¬ IsOpen ({a} : Set X)) :
    off(pt(a,t)) ⊆ closure rest(a,t) := by
  have lim : a ∈ closure ({a}ᶜ : Set X) := by
    apply mem_closure_iff.mpr; intro U op mem; by_contra! empty
    have eq : U = {a} := subset_antisymm (fun x hx ↦ by
      by_contra ne; exact (not_nonempty_iff_eq_empty.mpr empty) ⟨x,hx,ne⟩)
      (singleton_subset_iff.mpr mem)
    exact h (eq ▸ op)
  intro z hz; by_cases zO : z ∈ outer(a,t)
  · obtain ⟨s,_,rfl⟩ := zO
    have c : Continuous (fun x : X ↦ pt(x,s)) :=
      (qcont X).comp (continuous_id.prodMk continuous_const)
    apply closure_mono (t := rest(a,t)) (s := (fun x : X ↦ pt(x,s)) '' ({a}ᶜ : Set X)) _
      (mem_closure_image c.continuousAt lim)
    rintro _ ⟨b,ne,rfl⟩; exact (in_rest X a b t s hi).mpr (Or.inl ne)
  · exact subset_closure ⟨hz,zO⟩

private lemma open_parts (a : X) (t : J) (hi : t < 1) (iso : IsClopen ({a} : Set X)) :
    IsOpen outer(a,t) ∧ IsOpen rest(a,t) := by
  have : Nonempty X := ⟨a⟩; let q := fun p : X × J ↦ pt(p.1,p.2)
  have qmap : IsQuotientMap q := quot X
  constructor <;> apply qmap.isOpen_preimage.mp
  · have eq : q ⁻¹' outer(a,t) = ({a} : Set X) ×ˢ Iio t := by
      ext ⟨b,r⟩; constructor
      · rintro ⟨s,hs,e⟩; obtain ⟨ba,rs⟩ := eq_pt X e.symm ((show s < t from hs).trans hi).ne
        exact ⟨ba,rs ▸ hs⟩
      · rintro ⟨(rfl : b = a),hr⟩; exact ⟨r,hr,rfl⟩
    rw [eq]; exact iso.2.prod isOpen_Iio
  · have eq : q ⁻¹' rest(a,t) = Prod.fst ⁻¹' ({a}ᶜ : Set X) ∪ Prod.snd ⁻¹' Ioi t :=
      Set.ext fun p ↦ in_rest X a p.1 t p.2 hi
    rw [eq]; exact (iso.1.isOpen_compl.preimage continuous_fst).union
      (isOpen_Ioi.preimage continuous_snd)

/-- **Ordinary cuts at interior points of a cone.**

Deleting a point of label $a$ at a strictly interior height disconnects the cone exactly
when $\{a\}$ is both open and closed. For a $T_1$ base this means precisely that $a$ is
isolated. If $a$ is not isolated, the part containing the apex and excluding the outer
segment of this arm is dense in the complement. If $\{a\}$ is clopen, those two parts
are the connected components.

Source: Ordinary-deletion and density criteria derived here. The cone construction follows
A. Hatcher, *Algebraic Topology*, Chapter 0, p. 9, with the interval coordinate reversed. -/
theorem interior_connected (a : X) (t : J) (lo : 0 < t) (hi : t < 1) :
    (IsConnected off(pt(a,t)) ↔ ¬ IsClopen ({a} : Set X)) ∧
    (¬ IsOpen ({a} : Set X) → off(pt(a,t)) ⊆ closure rest(a,t)) ∧
    (IsClopen ({a} : Set X) → connectedComponentIn off(pt(a,t)) (tip a) = outer(a,t) ∧
      connectedComponentIn off(pt(a,t)) apex = rest(a,t)) := by
  let O := outer(a,t); let R := rest(a,t); let D := off(pt(a,t))
  obtain ⟨pO,pR⟩ := parts X a t lo hi
  have oSub : O ⊆ D := by rintro _ ⟨s,hs,rfl⟩ h; exact (show s < t from hs).ne (eq_pt X h hi.ne).2
  have rSub : R ⊆ D := sdiff_subset
  have base : tip a ∈ O := ⟨0,lo,at_zero X a⟩
  have top : apex ∈ R := at_one X a ▸ (in_rest X a a t 1 hi).mpr (Or.inr hi)
  have cv : D ⊆ O ∪ R := fun z hz ↦ or_iff_not_imp_left.mpr fun ho ↦ ⟨hz,ho⟩
  have dis : Disjoint O R := disjoint_left.mpr fun _ ho hr ↦ hr.2 ho
  refine ⟨⟨fun con iso ↦ ?_,fun notcl ↦ ?_⟩,
    dense_rest X a t hi,fun iso ↦ ?_⟩
  · obtain ⟨op,rp⟩ := open_parts X a t hi iso
    exact top.2 (con.2.subset_left_of_subset_union op rp dis cv ⟨_,oSub base,base⟩ (rSub top))
  · by_cases op : IsOpen ({a} : Set X)
    · have nc : ¬ closure ({a} : Set X) ⊆ {a} := fun h ↦ notcl ⟨isClosed_of_closure_subset h,op⟩
      obtain ⟨b,hb,ne⟩ := not_subset.mp nc
      have inR : tip b ∈ R := at_zero X b ▸ (in_rest X a b t 0 hi).mpr (Or.inl ne)
      have lim : tip b ∈ closure O := closure_mono (s := tip '' {a})
        (by rintro _ ⟨_,rfl,rfl⟩; exact base)
        (mem_closure_image (TopCat.coneBase X).hom.continuous.continuousAt hb)
      have con : IsConnected (insert (tip b) O) := pO.isConnected.subset_closure
        (subset_insert _ _) (insert_subset lim subset_closure)
      have un := con.union ⟨tip b,mem_insert _ _,inR⟩ pR.isConnected
      have eq : insert (tip b) O ∪ R = D := subset_antisymm
        (union_subset (insert_subset (rSub inR) oSub) rSub)
        (cv.trans (union_subset_union_left _ (subset_insert _ _)))
      change IsConnected D; rwa [← eq]
    · exact pR.isConnected.subset_closure rSub (dense_rest X a t hi op)
  · obtain ⟨op,rp⟩ := open_parts X a t hi iso
    constructor
    · exact subset_antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union
        op rp dis ((connectedComponentIn_subset ..).trans cv)
        ⟨_,mem_connectedComponentIn (oSub base),base⟩)
        (pO.isConnected.2.subset_connectedComponentIn base oSub)
    · exact subset_antisymm (isPreconnected_connectedComponentIn.subset_right_of_subset_union
        op rp dis ((connectedComponentIn_subset ..).trans cv)
        ⟨_,mem_connectedComponentIn (rSub top),top⟩)
        (pR.isConnected.2.subset_connectedComponentIn top rSub)

/-- **Deleting the base tip of any cone arm leaves a path-connected space.**

The complement of the height-zero point on any arm of a cone is path connected, without
any separation or path-connectivity assumption on the base.

Source: Tip-deletion statement derived here. The cone construction follows A. Hatcher,
*Algebraic Topology*, Chapter 0, p. 9, with height one collapsed. -/
theorem tip_deletion (a : X) : IsPathConnected off(tip a) := by
  have : Nonempty X := ⟨a⟩; rw [← at_zero X a]
  refine ⟨apex,fun h ↦ zero_ne_one (α := J)
    ((height X a 0).symm.trans ((congrArg ht h.symm).trans (high X))),?_⟩
  intro z hz; obtain ⟨⟨b,r⟩,rfl⟩ := (quot X).surjective z
  apply JoinedIn.symm; apply to_apex X a b 0 r zero_ne_one; by_cases e : b = a
  · subst b; exact Or.inr (lt_of_le_of_ne bot_le
      (fun eq ↦ hz (congrArg (fun s : J ↦ pt(a,s)) eq.symm)))
  · exact Or.inl e

end ConePuncture
