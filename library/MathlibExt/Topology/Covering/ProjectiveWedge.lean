/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.ProjectiveWedgeModel
public import MathlibExt.Topology.Covering.ProjectiveWedgeSubgroups
public import MathlibExt.Topology.Covering.IntermediateFactor
public import Mathlib.Tactic

/-! # Classification of the covers of the wedge of two real projective planes -/

public section

noncomputable section
open Set Function Topology DihedralGroup
namespace ProjectiveWedge
local notation "D" => DihedralGroup 0
local notation "line" => Projectivization.sphereProjection (E := EuclideanSpace ℝ (Fin 3))
local notation "Sheet" p:arg => Set.Elem (p ⁻¹' singleton origin)
abbrev reflection (k : Bool) : D :=
  if k then sr 1 else sr 0

private lemma sq (k : Bool) : reflection k * reflection k = 1 := by
  cases k <;> simp [reflection]

private lemma generate : Subgroup.closure (range reflection) = ⊤ := by
  apply top_unique; intro g _; let H := Subgroup.closure (range reflection)
  have sx : sr (0 : ZMod 0) ∈ H := Subgroup.subset_closure ⟨false, rfl⟩
  have tx : sr (1 : ZMod 0) ∈ H := Subgroup.subset_closure ⟨true, rfl⟩
  have rot : r (1 : ZMod 0) ∈ H := by simpa using H.mul_mem sx tx
  have all (i : ℤ) : r (n := 0) i ∈ H := by
    have e := H.zpow_mem rot i
    rw [r_one_zpow] at e; exact e
  cases g with
  | r i => exact all i
  | sr i => change sr i ∈ H; simpa only [sr_mul_r, zero_add] using H.mul_mem sx (all i)

variable {F : Type*} (a : Bool → Equiv.Perm F) (ha : ∀ k i, a k (a k i) = i)

include ha in
private def representation : D →* Equiv.Perm F := by
  let s := a false; let t := a true; let u := s * t
  have ss : s * s = 1 := Equiv.ext (ha false); have tt : t * t = 1 := Equiv.ext (ha true)
  have si : s⁻¹ = s := inv_eq_of_mul_eq_one_left ss
  have ti : t⁻¹ = t := inv_eq_of_mul_eq_one_left tt
  have cu : MulAut.conj s u = u⁻¹ := by
    change s * (s * t) * s⁻¹ = (s * t)⁻¹
    rw [← mul_assoc, ss, one_mul, mul_inv_rev, ti]
  have cross (n : ℤ) : u ^ n * s = s * u ^ (-n) :=
    by
    have e := (map_zpow (MulAut.conj s) u (-n)).trans (congrArg (· ^ (-n)) cu)
    rw [inv_zpow, ← zpow_neg, neg_neg] at e
    change s * u ^ (-n) * s⁻¹ = u ^ n at e; rw [← e]; group
  let pow (i : ℤ) := u ^ i
  refine
    {
      toFun := fun g ↦
        match g with
        | r i => pow i
        | sr i => s * pow i,
      map_one' := zpow_zero _, map_mul' := ?_ }
  rintro (i | i) (j | j) <;> change ℤ at i j
  · exact zpow_add u i j
  · change s * u ^ (j - i : ℤ) = u ^ (i : ℤ) * (s * u ^ (j : ℤ))
    rw [← mul_assoc, cross, mul_assoc, ← zpow_add]; congr 2; abel
  · change s * u ^ (i + j : ℤ) = (s * u ^ (i : ℤ)) * u ^ (j : ℤ)
    rw [zpow_add, mul_assoc]
  · change u ^ (j - i : ℤ) = (s * u ^ (i : ℤ)) * (s * u ^ (j : ℤ))
    rw [← mul_assoc, mul_assoc s (u ^ (i : ℤ)) s, cross, ← mul_assoc, ss, one_mul, ←
      zpow_add]
    congr 1; abel

private lemma rep_ref (k : Bool) : representation a ha (reflection k) = a k := by
  cases k
  · change a false * (a false * a true) ^ (0 : ℤ) = a false; simp
  · change a false * (a false * a true) ^ (1 : ℤ) = a true
    rw [zpow_one, ← mul_assoc, show a false * a false = 1 from Equiv.ext (ha false),
      one_mul]

variable [MulAction D F]

abbrev actionPair (F : Type*) [MulAction D F] (k : Bool) : Equiv.Perm F :=
  MulAction.toPerm (reflection k)

lemma involutive (k : Bool) (i : F) : actionPair F k (actionPair F k i) = i := by
  change reflection k • (reflection k • i) = i; rw [← mul_smul, sq, one_smul]

variable [TopologicalSpace F] [DiscreteTopology F]

omit [DiscreteTopology F] in
private lemma orbit_join (g : D) (i : F) :
    Joined (vertex (actionPair F) i) (vertex (actionPair F) (g • i)) := by
  have h : g ∈ Subgroup.closure (range reflection) := generate ▸ Subgroup.mem_top g
  induction h using Subgroup.closure_induction generalizing i with
  | mem x hm => obtain ⟨k, rfl⟩ := hm; exact edge_join _ involutive k i
  | one => simpa only [one_smul] using Joined.refl (vertex (actionPair F) i)
  | mul x y _ _ hx hy => rw [mul_smul]; exact (hy i).trans (hx _)
  | inv x _ hx => have h := hx (x⁻¹ • i); simpa using h.symm

omit [DiscreteTopology F] in
private lemma connected_model [Nonempty F] (tr : ∀ i j : F, ∃ g : D, g • i = j) :
    PathConnectedSpace (Model (actionPair F)) := by
  constructor
  · exact ⟨vertex _ (Classical.arbitrary F)⟩
  · intro x y; obtain ⟨i, hi⟩ := near_vertex (actionPair F) x
    obtain ⟨j, hj⟩ := near_vertex (actionPair F) y; obtain ⟨g, rfl⟩ := tr i j
    exact hi.symm.trans ((orbit_join g i).trans hj)

private lemma single_orbit [PreconnectedSpace (Model (actionPair F))] (i j : F) :
    ∃ g : D, g • i = j := by
  classical
  let f (v : F) := decide (v ∈ MulAction.orbit D i)
  have inv (k : Bool) (v : F) : f (actionPair F k v) = f v :=
    by
    have h : (reflection k • v ∈ MulAction.orbit D i) ↔ v ∈ MulAction.orbit D i := by
      rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, MulAction.orbit_smul]
    change decide _ = decide _
    simp only [show actionPair F k v = reflection k • v from rfl, h]
  obtain ⟨c, h⟩ := invariant_color (actionPair F) f inv
  have ij : f i = f j :=
    (h i).symm.trans ((c.continuous.isConst_of_preconnectedSpace _ _).trans (h j))
  exact
    of_decide_eq_true
      (ij.symm.trans (by apply decide_eq_true; exact MulAction.mem_orbit_self i))

scoped instance cosetTop (H : Subgroup D) : TopologicalSpace (D ⧸ H) :=
  ⊥

scoped instance cosetDisc (H : Subgroup D) : DiscreteTopology (D ⧸ H) :=
  ⟨rfl⟩

local notation "Pair" H:arg => actionPair (D ⧸ H)
local notation "Cover" H:arg => Model (Pair H)
def down (H : Subgroup D) :=
  projection (Pair H)

lemma down_cover (H : Subgroup D) : IsCoveringMap (down H) :=
  modelCover _ involutive

instance down_connected (H : Subgroup D) : PathConnectedSpace (Cover H) :=
  connected_model (MulAction.exists_smul_eq D)

lemma sheet_number (H : Subgroup D) (x : Base) : Nat.card (down H ⁻¹' {x}) = H.index :=
  Nat.card_congr (label (Pair H) x).symm

private lemma equivariant {A B : Type*} [MulAction D A] [MulAction D B] (f : A → B)
    (eq : ∀ k i, f (actionPair A k i) = actionPair B k (f i)) (g : D) (i : A) :
    f (g • i) = g • f i := by
  have h : g ∈ Subgroup.closure (range reflection) := generate ▸ Subgroup.mem_top g
  induction h using Subgroup.closure_induction generalizing i with
  | mem x hm => obtain ⟨k, rfl⟩ := hm; exact eq k i
  | one => simp
  | mul x y _ _ hx hy => rw [mul_smul, mul_smul, hx, hy]
  | inv x _ hx =>
    have h := hx (x⁻¹ • i); rw [smul_inv_smul] at h
    simpa using (congrArg (fun z : B ↦ x⁻¹ • z) h).symm

private def orbitMap {A : Type*} [MulAction D A] (i : A)
    (tr : ∀ j : A, ∃ g : D, g • i = j) : (D ⧸ MulAction.stabilizer D i) ≃ A :=
  (MulAction.orbitEquivQuotientStabilizer D i).symm.trans
    (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun j ↦ ⟨⟨j, tr j⟩, rfl⟩⟩)

private lemma orbit_natural {A : Type*} [MulAction D A] (i : A) (tr) (g : D)
    (x : D ⧸ MulAction.stabilizer D i) : orbitMap i tr (g • x) = g • orbitMap i tr x :=
  by obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x; exact mul_smul g h i

variable {E : Type*} [TopologicalSpace E] {p : E → Base} (hp : IsCoveringMap p)

@[instance_reducible]
private def acts : MulAction D (Sheet p) :=
  MulAction.compHom _ (representation (step hp) (step_twice hp))

private lemma actions_eq (k : Bool) : @actionPair (Sheet p) (acts hp) k = step hp k := by
  apply Equiv.ext; intro i
  change (representation (step hp) (step_twice hp) (reflection k)) i = step hp k i
  exact
    congrArg (fun v : Equiv.Perm (Sheet p) ↦ v i) (rep_ref (step hp) (step_twice hp) k)

include hp in
private lemma comparison (e : Sheet p) [ConnectedSpace E] :
    ∃ H : Subgroup D,
      ∃ T : Cover H ≃ₜ E,
        (∀ x, p (T x) = down H x) ∧ T (vertex (Pair H) (QuotientGroup.mk 1)) = e.val := by
  let := acts hp; let : DiscreteTopology (Sheet p) := (hp origin).1
  have h (k : Bool) (i : Sheet p) :
    (Equiv.refl _ : Sheet p ≃ Sheet p) (actionPair _ k i) = step hp k i :=
    congrFun (congrArg DFunLike.coe (actions_eq hp k)) i
  let A := relabel _ _ (Equiv.refl _) h; let J := A.trans (reconstruction hp)
  let : PreconnectedSpace (Model (actionPair (Sheet p))) :=
    preconnectedSpace_iff_univ.mpr
      (J.isPreconnected_image.mp (by simp [J.surjective.range_eq, isPreconnected_univ]))
  let H := MulAction.stabilizer D e; let tr := single_orbit e; let u := orbitMap e tr
  let L :=
    relabel (Pair H) (actionPair (Sheet p)) u
      (fun k i ↦ orbit_natural e tr (reflection k) i)
  refine
    ⟨H, L.trans J, fun x ↦
      (reconstruct_over hp _).trans
        ((relabel_over _ _ _ h _).trans (relabel_over _ _ u _ x)),
      ?_⟩
  change reconstruction hp (A (L (vertex (Pair H) _))) = _
  have atL :=
    relabel_vertex (Pair H) (actionPair (Sheet p)) u
      (fun k i ↦ orbit_natural e tr (reflection k) i) (QuotientGroup.mk 1)
  have atA :=
    relabel_vertex (actionPair (Sheet p)) (step hp) (Equiv.refl _) h
      (u (QuotientGroup.mk 1))
  exact
    (congrArg ((reconstruction hp) ∘ A) atL).trans
      ((congrArg (reconstruction hp) atA).trans
        ((reconstruct_vertex hp _).trans
          (congrArg Subtype.val (show u (QuotientGroup.mk 1) = e from one_smul D e))))

private lemma undo (H : Subgroup D) (g : D) :
    (H.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = H := by
  ext v; rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
  change g⁻¹ * ((g⁻¹)⁻¹ * v * g⁻¹) * g ∈ H ↔ v ∈ H; group

private lemma coset_iso (H K : Subgroup D) :
    (∃ u : (D ⧸ H) ≃ (D ⧸ K), ∀ k i, u ((Pair H) k i) = (Pair K) k (u i)) ↔
      K ∈ H.conjugateSubgroups := by
  constructor
  · rintro ⟨u, hu⟩; let o : D ⧸ H := QuotientGroup.mk 1
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (u o)
    have eq : MulAction.stabilizer D (u o) = MulAction.stabilizer D o := by
      ext v
      change v • u o = u o ↔ v • o = o; rw [← equivariant u hu v o, u.injective.eq_iff]
    have atg : QuotientGroup.mk (s := K) g = g • (QuotientGroup.mk (s := K) 1) :=
      congrArg QuotientGroup.mk (mul_one _).symm
    have key : K.map (MulAut.conj g).toMonoidHom = H := by
      rw [← hg, atg, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
        MulAction.stabilizer_quotient H, MulAction.stabilizer_quotient K] at eq
      exact eq
    refine ⟨g⁻¹, ?_⟩; change H.map (MulAut.conj g⁻¹).toMonoidHom = K
    exact
      (congrArg (fun J : Subgroup D ↦ J.map (MulAut.conj g⁻¹).toMonoidHom)
            key.symm).trans
        (undo K g)
  · rintro ⟨g, hg⟩; let o : D ⧸ K := QuotientGroup.mk (g⁻¹)
    have stab : MulAction.stabilizer D o = H :=
      by
      have ho : o = g⁻¹ • (QuotientGroup.mk (s := K) 1) :=
        congrArg QuotientGroup.mk (mul_one _).symm
      rw [ho, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
        MulAction.stabilizer_quotient]
      change H.map (MulAut.conj g).toMonoidHom = K at hg
      exact
        (congrArg (fun J : Subgroup D ↦ J.map (MulAut.conj g⁻¹).toMonoidHom)
              hg.symm).trans
          (undo H g)
    subst H
    exact
      ⟨orbitMap o (MulAction.exists_smul_eq D o), fun k i ↦
        orbit_natural o _ (reflection k) i⟩

/-! ## Marked and unmarked classification -/
abbrev IsModel (p : E → Base) (H : Subgroup D) :=
  ∃ T : Cover H ≃ₜ E, ∀ x, p (T x) = down H x

private lemma model_iso (H K : Subgroup D) :
    IsModel (down K) H ↔ K ∈ H.conjugateSubgroups :=
  (iso_iff (Pair H) involutive (Pair K) involutive).trans (coset_iso H K)

private lemma transfer_model {p : E → Base} {H K : Subgroup D} (T : Cover K ≃ₜ E)
    (overEq : ∀ x, p (T x) = down K x) : IsModel p H ↔ IsModel (down K) H := by
  constructor
  · rintro ⟨F, h⟩
    exact
      ⟨F.trans T.symm, fun x ↦
        (overEq _).symm.trans ((congrArg p (T.apply_symm_apply _)).trans (h x))⟩
  · rintro ⟨F, h⟩; exact ⟨F.trans T, fun x ↦ (overEq _).trans (h x)⟩

include hp in
private lemma model_exists [ConnectedSpace E] :
    ∃ n, ∃ c : Shape n, IsModel p (subgroup (code c)) := by
  obtain ⟨e, he⟩ := hp.surjective origin
  obtain ⟨H, T, overEq, _⟩ := comparison hp ⟨e, he⟩
  obtain ⟨n, c, conj⟩ := representative H
  obtain ⟨L, hL⟩ := (model_iso H _).mpr conj
  exact
    ⟨n, c,
      ⟨L.symm.trans T, fun x ↦
        (overEq _).trans ((hL _).symm.trans (congrArg (down _) (L.apply_symm_apply x)))⟩⟩

private lemma degree_model (H : Subgroup D) (h : IsModel p H) (x : Base) :
    Nat.card (p ⁻¹' {x}) = H.index := by
  obtain ⟨T, overEq⟩ := h
  let e : ((down H) ⁻¹' {x}) ≃ (p ⁻¹' {x}) :=
    T.toEquiv.subtypeEquiv fun u ↦ (show down H u = x ↔ p (T u) = x by rw [overEq])
  exact (Nat.card_congr e.symm).trans (sheet_number H x)

include hp in
/-- **Every connected cover of the projective-plane wedge has a unique unmarked model.**

Fix the identity on the ordered wedge of two real projective planes. Every connected covering
with fibre cardinality parameter $n$ is isomorphic over the wedge to exactly one model: the
chain of first end type, the second end type for even $n$, or the translation model for even
$n$. The parameter is the number of sheets when finite and zero for infinitely many sheets.

Source: The classification is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
§1.3, Exercise 14, printed p. 80. -/
theorem classify [ConnectedSpace E] (n : ℕ) (hn : Nat.card (p ⁻¹' {origin}) = n) :
    ∃! c : Shape n, IsModel p (subgroup (code c)) := by
  obtain ⟨m, c, h⟩ := model_exists hp
  have mc : m = n := (degree c).symm.trans ((degree_model _ h origin).symm.trans hn)
  subst m
  refine ⟨c, h, ?_⟩; obtain ⟨T, overEq⟩ := h; intro d hd
  exact (distinct d c).mp ((model_iso ..).mp ((transfer_model T overEq).mp hd))

theorem equivalent_iff {n : ℕ} (c d : Shape n) :
    IsModel (down (subgroup (code d))) (subgroup (code c)) ↔ c = d :=
  (model_iso ..).trans (distinct c d)

theorem model_degree {n : ℕ} (c : Shape n) (x : Base) :
    Nat.card ((down (subgroup (code c))) ⁻¹' {x}) = n :=
  (sheet_number _ x).trans (degree c)

lemma infinite_iff {n : ℕ} (c : Shape n) (x : Base) :
    Infinite ((down (subgroup (code c))) ⁻¹' {x}) ↔ n = 0 := by
  let H := subgroup (code c)
  let : Nonempty (down H ⁻¹' {x}) := ⟨label (Pair H) x (QuotientGroup.mk 1)⟩
  constructor
  · intro h; let := h; exact (model_degree c x).symm.trans Nat.card_eq_zero_of_infinite
  · intro h; subst n; apply of_not_not; intro nf; let := not_infinite_iff_finite.mp nf
    have pos := Nat.card_pos (α := down H ⁻¹' {x}); exact (model_degree c x).not_gt pos

/-! ## The universal line of spheres -/
scoped instance regularTop : TopologicalSpace D :=
  ⊥

scoped instance regularDisc : DiscreteTopology D :=
  ⟨rfl⟩

local notation "Regular" => Model (actionPair D)
private instance regularPC : PathConnectedSpace Regular :=
  connected_model
    (fun i j ↦ ⟨j * i⁻¹, inv_mul_cancel_right j i⟩)

-- The regular sheet set maps equivariantly to the fibre of the based path universal cover.
-- The induced map over the wedge is itself a covering. Since its target is simply connected,
-- it is a homeomorphism. This identifies the actual chain, not only its incidence graph.
/-- **The universal cover of the projective-plane wedge is a line of spheres.**

On the regular sheet set of the infinite dihedral group, glue the two colours of spheres by
the two generating reflections. The projection to the corresponding lines on the ordered
projective planes is a covering, and its total space is simply connected.

Source: The classification is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition,
§1.3, Exercise 14, printed p. 80. -/
theorem universal :
    IsCoveringMap (projection (actionPair D)) ∧ SimplyConnectedSpace Regular := by
  let P := UniversalCover.proj (x₀ := origin); let U := UniversalCover origin
  have hu : IsCoveringMap P := UniversalCover.isCoveringMap_proj
  let e : Sheet P := ⟨UniversalCover.basepoint origin, UniversalCover.proj_basepoint _⟩
  let := acts hu; let : DiscreteTopology (Sheet P) := (hu origin).1
  let f (g : D) := g • e
  have commute (k : Bool) (g : D) : f (actionPair D k g) = step hu k (f g) := by
    change (reflection k * g) • e = _; rw [mul_smul]
    exact
      congrArg (fun v : Equiv.Perm (Sheet P) ↦ v (f g))
        (rep_ref (step hu) (step_twice hu) k)
  let F : Regular → U := (reconstruction hu) ∘ rename (actionPair D) (step hu) f commute
  have c : Continuous F :=
    (reconstruction hu).continuous.comp (continuous_rename _ _ f commute)
  have eq : P ∘ F = projection (actionPair D) :=
    funext fun x ↦ (reconstruct_over hu _).trans (rename_over _ _ f commute x)
  have hp' : IsCoveringMap (projection (actionPair D)) := modelCover _ involutive
  have Q : IsCoveringMap F := hu.of_comp_of_locallyConnectedSpace (eq ▸ hp') c
  let : SimplyConnectedSpace U := UniversalCover.simplyConnectedSpace
  exact
    ⟨hp',
      Q.isHomeomorph_of_pathConnectedSpace.homeomorph.toHomotopyEquiv.simplyConnectedSpace⟩

lemma regular_junction (g : D) (k : Bool) :
    globe (actionPair D) k g (-(AlgebraicTopology.northPt 2)) =
      vertex (actionPair D) (reflection k * g) :=
  (globe_flip _ involutive k g _).trans (globe_mark ..)

def markEdge (n : ℤ) : D :=
  if n % 2 = 0 then r (-(n / 2)) else sr (-(n / 2))

-- Consecutive sheets on the line alternate the two projective summands.
private def location : D → ℤ
  | r i => -2 * (show ℤ from i)
  | sr i => 1 - 2 * (show ℤ from i)

private lemma location_mark (n : ℤ) : location (markEdge n) = n := by
  unfold markEdge; split_ifs with e
  · change -2 * -(n / 2) = n; omega
  · change 1 - 2 * -(n / 2) = n; omega

lemma line_bijective : Bijective markEdge := by
  refine
    ⟨fun i j e ↦
      (location_mark i).symm.trans ((congrArg location e).trans (location_mark j)), ?_⟩
  rintro (i | i) <;> change ℤ at i
  · refine ⟨-2 * i, ?_⟩; rw [markEdge, ite_eq_left (by omega)]
    apply congrArg (r (n := 0)); change -(-2 * i / 2) = i; omega
  · refine ⟨1 - 2 * i, ?_⟩; rw [markEdge, ite_eq_right (by omega)]
    apply congrArg (sr (n := 0)); change -((1 - 2 * i) / 2) = i; omega

lemma line_step (n : ℤ) :
    reflection (decide (n % 2 = 1)) * markEdge n = markEdge (n + 1) := by
  by_cases h : n % 2 = 0
  · have h1 : n % 2 ≠ 1 := by omega
    rw [markEdge, markEdge, ite_eq_left h, ite_eq_right (show (n + 1) % 2 ≠ 0 by omega),
      decide_eq_false h1]
    apply congrArg (sr (n := 0)); change 0 + -(n / 2) = -((n + 1) / 2); omega
  · have h1 : n % 2 = 1 := by omega
    rw [markEdge, markEdge, ite_eq_right h, ite_eq_left (show (n + 1) % 2 = 0 by omega),
      decide_eq_true h1]
    apply congrArg (r (n := 0)); change -(n / 2) - 1 = -((n + 1) / 2); omega

private def coset (H : Subgroup D) (g : D) : D ⧸ H :=
  QuotientGroup.mk g

private lemma coset_step (H : Subgroup D) (k : Bool) (g : D) :
    coset H (actionPair D k g) = (Pair H) k (coset H g) := rfl

def factor (H : Subgroup D) : Regular → Cover H :=
  rename (actionPair D) (Pair H) (coset H) (coset_step H)

lemma factor_over (H : Subgroup D) (x : Regular) :
    down H (factor H x) = projection (actionPair D) x :=
  rename_over _ _ _ (coset_step H) _

lemma factor_cover (H : Subgroup D) : IsCoveringMap (factor H) :=
  (down_cover H).of_comp_of_locallyConnectedSpace
    (show IsCoveringMap (down H ∘ factor H) by
      rw [show down H ∘ factor H = projection (actionPair D) from
          funext (factor_over H)]
      exact universal.1)
    (continuous_rename _ _ _ (coset_step H))

def junction (H : Subgroup D) (i : ℤ) : Cover H :=
  vertex (Pair H) (coset H (markEdge i))

lemma junctions (H : Subgroup D) (x : down H ⁻¹' {origin}) :
    ∃ i, junction H i = x.val := by
  obtain ⟨v, e⟩ := (label (Pair H) origin).surjective x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  obtain ⟨i, rfl⟩ := line_bijective.surjective g
  exact ⟨i, (label_vertex ..).symm.trans (congrArg Subtype.val e)⟩

private lemma mark_r (i k : ℤ) : markEdge i * r k = markEdge (i - 2 * k) := by
  by_cases h : i % 2 = 0
  · rw [markEdge, markEdge, ite_eq_left h, ite_eq_left (by omega)]
    apply congrArg (r (n := 0)); change -(i / 2) + k = -((i - 2 * k) / 2); omega
  · rw [markEdge, markEdge, ite_eq_right h, ite_eq_right (by omega)]
    apply congrArg (sr (n := 0)); change -(i / 2) + k = -((i - 2 * k) / 2); omega

private lemma mark_sr (i k : ℤ) : markEdge i * sr k = markEdge (1 - 2 * k - i) := by
  by_cases h : i % 2 = 0
  · rw [markEdge, markEdge, ite_eq_left h, ite_eq_right (by omega)]
    apply congrArg (sr (n := 0)); change k - -(i / 2) = -((1 - 2 * k - i) / 2); omega
  · rw [markEdge, markEdge, ite_eq_right h, ite_eq_left (by omega)]
    apply congrArg (r (n := 0)); change k - -(i / 2) = -((1 - 2 * k - i) / 2); omega

private lemma junction_eq (H : Subgroup D) (i j : ℤ) :
    junction H i = junction H j ↔ ∃ h ∈ H, markEdge i * h = markEdge j := by
  change vertex _ _ = vertex _ _ ↔ _; rw [(vertex_inj _).eq_iff]
  change QuotientGroup.mk (s := H) (markEdge i) = QuotientGroup.mk (markEdge j) ↔ _
  rw [QuotientGroup.eq]; constructor
  · exact fun h ↦ ⟨_, h, mul_inv_cancel_left ..⟩
  · rintro ⟨h, mem, e⟩; rw [← e, inv_mul_cancel_left]; exact mem

/-- **Translation-only covers identify junctions by twice the translation period.**

Index junctions along the alternating line of spheres by integers. In the quotient by the
subgroup generated by translation through $m$ dihedral rotation steps, junctions $i$ and $j$
coincide exactly when $2m$ divides $j-i$. For $m=0$ no distinct junctions are identified.

Source: Derived here for the classification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 14, printed p. 80. -/
theorem cycle_junctions (m : ℕ) (i j : ℤ) :
    junction (turns m) i = junction (turns m) j ↔ (2 * (m : ℤ)) ∣ j - i := by
  rw [junction_eq]; constructor
  · rintro ⟨k | k, h, e⟩
    · change ℤ at k; obtain ⟨l, rfl⟩ := (rotation_mem_turns m k).mp h; rw [mark_r] at e
      obtain rfl := line_bijective.injective e; exact ⟨-l, by ring⟩
    · exact (reflection_not_turns m k h).elim
  · rintro ⟨l, h⟩
    refine
      ⟨r (-(m : ℤ) * l), (rotation_mem_turns m (-(m : ℤ) * l)).mpr ⟨-l, by ring⟩, ?_⟩
    rw [mark_r]; congr 1; linarith only [h]

/-- **A reflected projective-wedge cover folds the line of junctions about a half-integer.**

For translation period $m$ and reflection offset $a$, two junctions $i,j$ on the integer line
coincide exactly when $j$ is congruent to $i$ or to $1-2a-i$ modulo $2m$. At $m=0$, congruence
means equality.

Source: Derived here for the classification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 14, printed p. 80. -/
theorem folded_junctions (m : ℕ) (a i j : ℤ) :
    junction (mirrored m a) i = junction (mirrored m a) j ↔
      (2 * (m : ℤ)) ∣ j - i ∨ (2 * (m : ℤ)) ∣ j - (1 - 2 * a - i) := by
  rw [junction_eq]; constructor
  · rintro ⟨k | k, h, e⟩ <;> change ℤ at k
    · left; obtain ⟨l, rfl⟩ := (rotation_mem_mirrored m _ k).mp h; rw [mark_r] at e
      obtain rfl := line_bijective.injective e; exact ⟨-l, by ring⟩
    · right; obtain ⟨l, hl⟩ := (reflection_mem_mirrored m a k).mp h; rw [mark_sr] at e
      obtain rfl := line_bijective.injective e; exact ⟨l, by linear_combination 2 * hl⟩
  · rintro (⟨l, h⟩ | ⟨l, h⟩)
    · refine
        ⟨r (-(m : ℤ) * l), (rotation_mem_mirrored m a (-(m : ℤ) * l)).mpr ⟨-l, by ring⟩,
          ?_⟩
      rw [mark_r]; congr 1; linarith only [h]
    · refine
        ⟨sr (a - (m : ℤ) * l : ℤ),
          (reflection_mem_mirrored m a (a - m * l)).mpr ⟨l, by ring⟩, ?_⟩
      rw [mark_sr]; congr 1
      linarith only [h]

-- The sphere between junctions i and i+1 uses colour i mod 2; if these junctions agree,
-- its two antipodes are identified and the actual piece is an embedded projective plane.
def piece (H : Subgroup D) (i : ℤ) :=
  globe (Pair H) (decide (i % 2 = 1)) (coset H (markEdge i))

lemma piece_ends (H : Subgroup D) (i : ℤ) :
    piece H i (AlgebraicTopology.northPt 2) = junction H i ∧
      piece H i (-(AlgebraicTopology.northPt 2)) = junction H (i + 1) :=
  by
  refine ⟨globe_mark .., ?_⟩; rw [piece, globe_flip _ involutive, globe_mark]
  exact congrArg (vertex (Pair H) ∘ coset H) (line_step i)

/-- **A projective-wedge covering piece is a sphere or an end projective plane.**

In the coset model for any subgroup of the infinite dihedral group, a piece joining two
different junctions is a closed embedded sphere. When its two junctions coincide, the
parametrization instead factors through the antipodal projection as a closed embedding of the
real projective plane.

Source: Derived here for the classification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 14, printed p. 80. -/
lemma piece_type (H : Subgroup D) (i : ℤ) :
    (junction H i ≠ junction H (i + 1) → IsClosedEmbedding (piece H i)) ∧
      (junction H i = junction H (i + 1) →
        ∃ f : C(_, Cover H), IsClosedEmbedding f ∧ ∀ z, f (line z) = piece H i z) := by
  have eq :
    (Pair H) (decide (i % 2 = 1)) (coset H (markEdge i)) = coset H (markEdge (i + 1)) :=
    congrArg (coset H) (line_step i)
  have rel :
    (Pair H) (decide (i % 2 = 1)) (coset H (markEdge i)) = coset H (markEdge i) ↔
      junction H i = junction H (i + 1) :=
    by
    rw [eq]; change _ ↔ vertex (Pair H) _ = vertex _ _
    rw [(vertex_inj _).eq_iff, eq_comm]
  exact
    ⟨fun h ↦ moving_sphere _ involutive _ _ (mt rel.mp h), fun h ↦
      fixed_plane _ involutive _ _ (rel.mpr h)⟩

lemma every_piece (H : Subgroup D) (x : Cover H) : ∃ i z, piece H i z = x := by
  obtain ⟨k, v, z, rfl⟩ := spheres_cover (Pair H) x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  obtain ⟨i, rfl⟩ := line_bijective.surjective g
  by_cases e : decide (i % 2 = 1) = k
  · exact ⟨i, z, e ▸ rfl⟩
  · have f : decide ((i - 1) % 2 = 1) = k := by cases k <;> simp_all <;> omega
    have adj := line_step (i - 1); rw [sub_add_cancel, f] at adj
    refine ⟨i - 1, -z, ?_⟩; rw [piece, f, globe_flip _ involutive]
    exact congrArg (fun v : D ⧸ H ↦ globe (Pair H) k v z) (congrArg (coset H) adj)

lemma cycle_no_ends (m : ℕ) (i : ℤ) :
    junction (turns m) i ≠ junction (turns m) (i + 1) := by
  rw [Ne, cycle_junctions]
  rintro ⟨l, h⟩; have : (2 : ℤ) ∣ 1 := ⟨(m : ℤ) * l, by linear_combination h⟩; omega

/-- **The projective-plane ends of a reflected cover occur at a single residue class.**

In a reflected model of period $m$ and offset $a$, the two junctions of piece $i$ coincide
exactly when $m$ divides $i+a$. For $m=0$ the only such index is $-a$.

Source: Derived here for the classification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 14, printed p. 80. -/
lemma folded_ends (m : ℕ) (a i : ℤ) :
    junction (mirrored m a) i = junction (mirrored m a) (i + 1) ↔ (m : ℤ) ∣ (i + a) := by
  rw [folded_junctions]; constructor
  · rintro (⟨l, h⟩ | ⟨l, h⟩)
    · have : (2 : ℤ) ∣ 1 := ⟨(m : ℤ) * l, by linear_combination h⟩; omega
    · exact ⟨l, by linarith only [h]⟩
  · rintro ⟨l, h⟩; right; exact ⟨l, by linear_combination 2 * h⟩

abbrev Marked (p : E → Base) (e : p ⁻¹' {origin}) (H : Subgroup D) :=
  ∃ T : Cover H ≃ₜ E,
    (∀ x, p (T x) = down H x) ∧ T (vertex (Pair H) (QuotientGroup.mk 1)) = e.val

private lemma marked_distinct (H K : Subgroup D) (T : Cover H ≃ₜ Cover K)
    (h : ∀ x, down K (T x) = down H x)
    (m :
      T (vertex (Pair H) (QuotientGroup.mk 1)) = vertex (Pair K) (QuotientGroup.mk 1)) :
    H = K := by
  obtain ⟨u, eq, atV⟩ := read_iso (Pair H) involutive (Pair K) involutive T h
  let i : D ⧸ H := QuotientGroup.mk 1; let j : D ⧸ K := QuotientGroup.mk 1
  have e : u i = j := vertex_inj (Pair K) ((atV i).symm.trans m)
  have stab : MulAction.stabilizer D i = MulAction.stabilizer D j := by
    ext g
    change g • i = i ↔ g • j = j; rw [← e, ← equivariant u eq, u.injective.eq_iff]
  exact
    (MulAction.stabilizer_quotient H).symm.trans
      (stab.trans (MulAction.stabilizer_quotient K))

include hp in
/-- **A marked connected cover of the projective-plane wedge has a unique subgroup model.**

For every connected covering of the ordered wedge of two real projective planes, choose a
point over the wedge point. There is a unique translation period and optional reflection
offset whose coset model is homeomorphic over the wedge to this covering, carrying the
identity coset to the chosen point.

Source: Derived here for the classification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 14, printed p. 80. -/
theorem classify_marked [ConnectedSpace E] (e : p ⁻¹' {origin}) :
    ∃! c : Kind, Marked p e (subgroup c) := by
  obtain ⟨H, T, h, m⟩ := comparison hp e
  obtain ⟨c, rfl⟩ := subgroup_bijective.surjective H; refine ⟨c, ⟨T, h, m⟩, ?_⟩
  rintro d ⟨L, l, n⟩; apply subgroup_bijective.injective
  exact
    marked_distinct _ _ (L.trans T.symm)
      (fun x ↦ (h _).symm.trans ((congrArg p (T.apply_symm_apply _)).trans (l x)))
      (T.symm_apply_eq.mpr (n.trans m.symm))

theorem trivial_model : SimplyConnectedSpace (Cover(turns 0)) := by
  have H : turns 0 = ⊥ := by
    ext g
    cases g with
    | r i =>
      rw [rotation_mem_turns 0 (show ℤ from i)]
      change (0 : ℤ) ∣ (show ℤ from i) ↔ r i = r 0
      rw [zero_dvd_iff, DihedralGroup.r.injEq]
      rfl
    | sr i =>
      exact
        iff_of_false (reflection_not_turns 0 i)
          (fun e ↦ by
            change sr i = r 0 at e
            cases e)
  rw [H]
  let l : D ≃ D ⧸ (⊥ : Subgroup D) :=
    Equiv.ofBijective (coset ⊥)
      ⟨fun x y h ↦ by
        have n := QuotientGroup.eq.mp h
        exact inv_mul_eq_one.mp (show x⁻¹ * y = 1 from n), QuotientGroup.mk_surjective⟩
  let := universal.2
  exact
    (relabel (actionPair D) (Pair⊥) l
        (coset_step ⊥)).symm.toHomotopyEquiv.simplyConnectedSpace

end ProjectiveWedge
