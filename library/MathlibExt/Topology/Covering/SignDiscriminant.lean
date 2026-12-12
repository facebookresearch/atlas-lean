/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Algebra.Group.Units
import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.Topology.Covering.LiftingCriterion
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Tactic

/-! # The sign double cover of a finite covering

Number the sheets in a fiber and choose a sign. Relabeling by a permutation changes the sign
by its parity. The quotient has two points in each fiber of degree $n$, including $n=0,1$:
keeping the extra sign is essential in those degrees. Lifting a base loop permutes these two
points by the sign of the original sheet permutation. This is about a finite covering, not
about local homology orientations of a manifold.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s
  online edition, §1.3, pp. 68–70, for describing covering spaces by permutations of sheets.
  The sign cover, its low-degree convention and its product rule are derived here.
-/

public section

noncomputable section
open Function Set Topology Equiv

namespace SheetSign

variable {X E : Type*} {p : E → X} {n : ℕ} {x : X}

abbrev Numbering (p : E → X) (n : ℕ) (x : X) := Fin n ≃ (p ⁻¹' {x})

def parity {A : Type*} (a b : Fin n ≃ A) : ℤˣ := Perm.sign (b.trans a.symm)

private lemma diag {A : Type*} (a : Fin n ≃ A) : parity a a = 1 := by simp [parity]

private lemma cocycle {A : Type*} (a b c : Fin n ≃ A) : parity a b * parity b c = parity a c := by
  unfold parity; rw [← map_mul]; congr 1; apply Equiv.ext; intro i
  change a.symm (b (b.symm (c i))) = a.symm (c i); simp

abbrev SignedFrames (p : E → X) (n : ℕ) :=
  {w : X × (Fin n → E) × ℤˣ // ∃ a : Numbering p n w.1, ∀ i, (a i).val = w.2.1 i}

private def order (w : SignedFrames p n) : Numbering p n w.val.1 := w.property.choose

private lemma order_spec (w : SignedFrames p n) (i : Fin n) : (order w i).val = w.val.2.1 i :=
  w.property.choose_spec i

/- A signed enumeration before quotienting. -/
private def rep (a : Numbering p n x) (s : ℤˣ) : SignedFrames p n :=
  ⟨(x, fun i ↦ (a i).val, s), a, fun _ ↦ rfl⟩

private lemma order_rep (a : Numbering p n x) (s : ℤˣ) : order (rep a s) = a := by
  ext i; exact order_spec ..

def record (w : SignedFrames p n) : Σ y : X, Numbering p n y → ℤˣ :=
  ⟨w.val.1, fun b ↦ parity b (order w) * w.val.2.2⟩

/-- **Signed sheet orderings of a finite covering.**

For a map $p:E\to X$ with $n$ points in each fiber, take a point $x$, a bijection from
$\{0,\ldots,n-1\}$ to its fiber, and a sign. Relabeling the ordering by a permutation multiplies
the sign by the permutation's sign. Identify representatives by this rule and use the quotient
topology from the signed tuples of sheets. This is not merely orderings modulo even
permutations: even when $n=0$ or $1$, each fiber must retain two distinct choices.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The extra sign and the quotient of signed orderings are the construction here, not the
orientation cover defined from local homology of a manifold. -/
abbrev Space (p : E → X) (n : ℕ) := Quotient (Setoid.ker (@record _ _ p n))

private def quotient (w : SignedFrames p n) : Space p n := Quotient.mk _ w

def proj : Space p n → X :=
  Quotient.lift (fun w : SignedFrames p n ↦ w.val.1) fun _ _ h ↦ congrArg Sigma.fst h

def tag (a : Numbering p n x) (s : ℤˣ) : Space p n := quotient (rep a s)

theorem proj_tag (a : Numbering p n x) (s : ℤˣ) : proj (tag a s) = x := by rfl

private lemma rep_tag (w : SignedFrames p n) : tag (order w) w.val.2.2 = quotient w := by
  apply congrArg quotient; apply Subtype.ext
  exact Prod.ext rfl (Prod.ext (funext (order_spec w)) rfl)

private lemma record_rep (a : Numbering p n x) (s : ℤˣ) :
    record (rep a s) = ⟨x, fun b ↦ parity b a * s⟩ := by
  unfold record; rw [order_rep]; rfl

theorem change_tag (a b : Numbering p n x) (t : ℤˣ) : tag b t = tag a (parity a b * t) := by
  apply Quotient.sound; change record (rep b t) = record (rep a _); rw [record_rep, record_rep]
  exact congrArg (Sigma.mk x) (funext fun c ↦ by rw [← mul_assoc, cocycle])

theorem tag_permute (a : Numbering p n x) (σ : Perm (Fin n)) (s : ℤˣ) :
    tag (σ.trans a) s = tag a (Perm.sign σ * s) := by
  rw [change_tag a (σ.trans a)]; congr 2
  exact congrArg Perm.sign (Equiv.ext fun i ↦ a.symm_apply_apply (σ i))

theorem tag_inj (a : Numbering p n x) : Injective (tag a) := by
  intro s t h; have e : record (rep a s) = record (rep a t) := Quotient.exact h
  rw [record_rep, record_rep] at e
  simpa only [diag, one_mul] using congrFun (eq_of_heq (Sigma.mk.inj e).2) a

private lemma exists_tag (z : Space p n) (a : Numbering p n (proj z)) : ∃ s, tag a s = z := by
  obtain ⟨w⟩ := z; exact ⟨_, (change_tag a (order w) w.val.2.2).symm.trans (rep_tag w)⟩

def labels (a : Numbering p n x) : ℤˣ ≃ (proj (p := p) (n := n) ⁻¹' {x}) := by
  let f (s : ℤˣ) : proj (p := p) (n := n) ⁻¹' {x} := ⟨tag a s, rfl⟩
  apply Equiv.ofBijective f; refine ⟨fun _ _ h ↦ tag_inj a (congrArg Subtype.val h), ?_⟩
  rintro ⟨z, hz⟩; change proj z = x at hz; subst x; obtain ⟨s, hs⟩ := exists_tag z a
  exact ⟨s, Subtype.ext hs⟩

lemma labels_apply (a : Numbering p n x) (s : ℤˣ) : (labels a s).val = tag a s := by rfl

theorem surjective (h : ∀ y, Nonempty (Numbering p n y)) : Surjective (@proj X E p n) :=
  fun y ↦ ⟨tag (h y).some 1, proj_tag ..⟩

variable [TopologicalSpace E] [TopologicalSpace X]

private lemma quotient_map : IsQuotientMap (@quotient X E p n) := isQuotientMap_quotient_mk'

private lemma proj_cont : Continuous (@proj X E p n) :=
  quotient_map.continuous_iff.mpr (continuous_fst.comp continuous_subtype_val)

private def chartEquiv {I : Type*} [TopologicalSpace I] {U : Set X}
    (H : p ⁻¹' U ≃ₜ U × I) (hH : ∀ a, ((H a).1 : X) = p a.val) (v : U) : (p ⁻¹' {v.val}) ≃ I where
  toFun a := (H ⟨a.val, show p a.val ∈ U by rw [show p a.val = v.val from a.2]; exact v.2⟩).2
  invFun j := ⟨(H.symm (v, j)).val, by
    change p (H.symm (v, j)).val = v.val; rw [← hH, H.apply_symm_apply]⟩
  left_inv a := by
    apply Subtype.ext
    let b : p ⁻¹' U := ⟨a.val,
      show p a.val ∈ U by rw [show p a.val = v.val from a.2]; exact v.2⟩
    have he : (v, (H b).2) = H b := Prod.ext (Subtype.ext (a.2.symm.trans (hH b).symm)) rfl
    change (H.symm (v, (H b).2)).val = a.val; rw [he, H.symm_apply_apply]
  right_inv j := by
    change (H ⟨(H.symm (v, j)).val, _⟩).2 = j; rw [Subtype.coe_eta, H.apply_symm_apply]

private lemma local_chart {I : Type*} [TopologicalSpace I] [DiscreteTopology I] {U : Set X}
    (hU : IsOpen U) (H : p ⁻¹' U ≃ₜ U × I) (hH : ∀ a, ((H a).1 : X) = p a.val)
    (a : Fin n ≃ I) (hx : x ∈ U) :
    IsEvenlyCovered (@proj X E p n) x (proj (p := p) (n := n) ⁻¹' {x}) := by
  classical
  let B := (@proj X E p n) ⁻¹' U
  let L (v : U) : Numbering p n v.val := a.trans (chartEquiv H hH v).symm
  let enc (z : U × ℤˣ) : B := ⟨tag (L z.1) z.2, z.1.2⟩
  have ce : Continuous enc := by
    apply Continuous.subtype_mk; apply quotient_map.continuous.comp; apply Continuous.subtype_mk
    refine (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_pi fun i ↦ ?_).prodMk continuous_snd)
    exact continuous_subtype_val.comp
      (H.symm.continuous.comp (continuous_fst.prodMk (continuous_const (y := a i))))
  have hi : Injective enc := by
    rintro ⟨v, s⟩ ⟨w, t⟩ h; obtain rfl : v = w := Subtype.ext (congrArg (fun b : B ↦ proj b.val) h)
    exact congrArg (Prod.mk v) (tag_inj (L v) (congrArg Subtype.val h))
  have hs : Surjective enc := by
    rintro ⟨z, hz⟩; obtain ⟨s, he⟩ := exists_tag z (L ⟨proj z, hz⟩)
    exact ⟨(⟨proj z, hz⟩, s), Subtype.ext he⟩
  let e := Equiv.ofBijective enc ⟨hi, hs⟩
  have res := quotient_map.restrictPreimage_isOpen (hU.preimage (proj_cont (p := p) (n := n)))
  let v (z : quotient ⁻¹' B) : U := ⟨z.val.val.1, z.2⟩
  let τ (z : quotient ⁻¹' B) := (order z.val).trans (L (v z)).symm
  have fv : Continuous v :=
    ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
  -- A change of charts is a locally constant permutation: the original sheet indices are
  -- continuous and there are only finitely many slots in this ordering.
  have fτ : Continuous (fun z : quotient ⁻¹' B ↦ ((τ z : Perm (Fin n)) : Fin n → Fin n)) := by
    apply continuous_pi; intro i
    let pt (z : quotient ⁻¹' B) : p ⁻¹' U :=
      ⟨(order z.val i).val,
        show p _ ∈ U by rw [(order z.val i).property]; exact (v z).property⟩
    have fc : Continuous pt := by
      apply Continuous.subtype_mk
      exact (((continuous_apply i).comp
        ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)).comp
        continuous_subtype_val).congr fun z ↦ (order_spec z.val i).symm
    exact (continuous_of_discreteTopology (f := a.symm)).comp ((H.continuous.comp fc).snd)
  let sign (g : Fin n → Fin n) : ℤˣ :=
    if h : Bijective g then Perm.sign (Equiv.ofBijective g h) else 1
  have hsign (g : Perm (Fin n)) : sign g = Perm.sign g := by
    dsimp only [sign]; rw [dite_eq_left g.bijective]
    exact congrArg Perm.sign (Equiv.ext fun _ ↦ rfl)
  let dec (z : quotient ⁻¹' B) : U × ℤˣ := (v z, sign (τ z) * z.val.val.2.2)
  have cd : Continuous dec := fv.prodMk (((continuous_of_discreteTopology (f := sign)).comp fτ).mul
    (((continuous_snd.comp continuous_snd).comp continuous_subtype_val).comp
        continuous_subtype_val))
  have ci : Continuous e.symm := by
    apply res.continuous_iff.mpr; apply cd.congr; intro z
    apply e.eq_symm_apply.mpr; apply Subtype.ext
    change tag (L (v z)) (sign (τ z) * z.val.val.2.2) = quotient z.val
    rw [hsign]; exact (change_tag (L (v z)) (order z.val) z.val.val.2.2).symm.trans (rep_tag z.val)
  let home : U × ℤˣ ≃ₜ B := { e with continuous_toFun := ce, continuous_invFun := ci }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ℤˣ)
    ⟨inferInstance, U, hx, hU, hU.preimage proj_cont, home.symm, fun z ↦
      congrArg (fun b : B ↦ proj b.val) (home.apply_symm_apply z)⟩

/-- **Signed orderings form an ordinary double cover.**

Suppose $p:E\to X$ is a covering and every fiber has the same finite size $n$. Project the space
of signed sheet orderings, modulo relabeling with its sign, to $X$. Over each evenly covered
neighborhood of $p$, an ordering of its sheets identifies the resulting space with the
neighborhood times $\{+1,-1\}$. In particular the projection is a surjective two-sheet covering
even for $n=0,1$. The base is not required to be connected or locally path-connected.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The double-cover charts for the signed quotient are derived here. -/
theorem covering (hp : IsCoveringMap p) (h : ∀ y, Nonempty (Numbering p n y)) :
    IsCoveringMap (@proj X E p n) := by
  intro y; obtain ⟨hd, U, hy, hU, _, H, hH⟩ := hp y; exact local_chart hU H hH (h y).some hy

omit [TopologicalSpace E] [TopologicalSpace X] in
theorem degree (a : Numbering p n x) : Nat.card (proj (p := p) (n := n) ⁻¹' {x}) = 2 :=
  (Nat.card_congr (labels a).symm).trans ((Nat.card_eq_fintype_card).trans Fintype.card_units_int)

variable (hp : IsCoveringMap p) (hc : ∀ y, Nonempty (Numbering p n y))

def along {y : X} (γ : Path.Homotopic.Quotient x y) : (p ⁻¹' {x}) ≃ (p ⁻¹' {y}) :=
  Equiv.ofBijective _ (hp.monodromy_bijective γ)

def character (a : Numbering p n x) : FundamentalGroup X x →* ℤˣ :=
  Perm.sign.comp (a.symm.permCongrHom.toMonoidHom.comp (hp.monodromyPerm x))

theorem character_apply (a : Numbering p n x) (g : FundamentalGroup X x) :
    character hp a g = Perm.sign (a.symm.permCongr (hp.monodromyPerm x g)) := by rfl

theorem character_congr {m : ℕ} (a : Numbering p n x) (b : Numbering p m x)
    (g : FundamentalGroup X x) :
    character hp a g = character hp b g := by
  apply Perm.sign_eq_sign_of_equiv _ _ (a.trans b.symm); intro i
  change b.symm (a (a.symm (hp.monodromy g.asHom (a i)))) =
    b.symm (hp.monodromy g.asHom (b (b.symm (a i))))
  simp

/-- **Path lifting in a sign cover transports the whole ordering.**

Choose a signed ordering $(a,s)$ of the sheets of a finite cover over the initial point of a
path. Lift the path separately from each sheet in the order $a$; the endpoints give a new
ordering $b$. In the sign double cover the lifted path ends at the class of $(b,s)$. The sign is
held fixed on this moving ordering, not necessarily with respect to an unrelated ordering chosen
at the endpoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The pointwise lifting description in the signed quotient is derived here. -/
theorem transport {y : X} (γ : Path.Homotopic.Quotient x y) (a : Numbering p n x) (s : ℤˣ) :
    ((covering hp hc).monodromy γ (labels a s)).val = tag (a.trans (along hp γ)) s := by
  obtain ⟨c⟩ := γ
  let l (i : Fin n) := hp.liftPath c (a i).val (c.source.trans (a i).property.symm)
  have proj_l (i : Fin n) (t : unitInterval) : p (l i t) = c t := congrFun (hp.liftPath_lifts ..) t
  have start (i : Fin n) : l i 0 = (a i).val := hp.liftPath_zero ..
  have one (i : Fin n) : l i 1 = (along hp (.mk c) (a i)).val := by rfl
  -- At intermediate times, the lifted slots still enumerate the whole fiber: transport
  -- along the corresponding initial segment is a bijection.
  have lift_order (t : unitInterval) : ∃ b : Numbering p n (c t), ∀ i, (b i).val = l i t := by
    let d : Path x (c t) := ⟨⟨fun u ↦ c (u * t), by fun_prop⟩, by simp [c.source], by simp⟩
    refine ⟨a.trans (along hp (.mk d)), fun i ↦ ?_⟩
    let v : C(unitInterval, E) := ⟨fun u ↦ l i (u * t), by fun_prop⟩
    have h := hp.monodromy_eq_apply_one (γ := d) (e := a i) (Γ := v)
        (funext fun u ↦ proj_l i (u * t)) (by simpa [v] using start i)
    exact h.trans (by simp [v])
  let w (t : unitInterval) : SignedFrames p n := ⟨(c t, fun i ↦ l i t, s), lift_order t⟩
  have cw : Continuous w := by
    apply Continuous.subtype_mk
    exact c.continuous.prodMk ((continuous_pi fun i ↦ (l i).continuous).prodMk continuous_const)
  let v : C(unitInterval, Space p n) := ⟨quotient ∘ w, quotient_map.continuous.comp cw⟩
  have z : w 0 = rep a s := Subtype.ext (Prod.ext c.source (Prod.ext (funext start) rfl))
  have e : w 1 = rep (a.trans (along hp (.mk c))) s :=
    Subtype.ext (Prod.ext c.target (Prod.ext (funext one) rfl))
  exact ((covering hp hc).monodromy_eq_apply_one (γ := c) (e := labels a s) (Γ := v) rfl
    (congrArg quotient z)).trans
    (congrArg quotient e)

/-- **A base loop exchanges the sign sheets precisely for an odd permutation.**

For a finite covering choose a numbering of the original sheets over a base point. This
identifies the two points of the sign cover there with $\{+1,-1\}$. If the original monodromy
permutation of a based loop is $\sigma$, its actual action on that two-point fiber is
$s\mapsto\operatorname{sgn}(\sigma)s$. Replacing the numbering conjugates $\sigma$ and leaves
the character unchanged.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The parity transport in the associated double cover is derived here. -/
theorem loop_sign (a : Numbering p n x) (g : FundamentalGroup X x) (s : ℤˣ) :
    (covering hp hc).monodromy g.asHom (labels a s) = labels a (character hp a g * s) := by
  have eq : parity a (a.trans (along hp g.asHom)) = character hp a g :=
    congrArg Perm.sign (Equiv.ext fun _ ↦ rfl)
  apply Subtype.ext; rw [transport hp hc, labels_apply, ← eq]; exact change_tag a _ s

/-- **The covering subgroup of a sign sheet is the even-monodromy kernel.**

Mark either point over $x$ in the sign double cover of a degree-$n$ covering. The image of the
fundamental group of the signed space at that mark in $\pi_1(X,x)$ is exactly the kernel of the
character taking a based loop to the sign of its original sheet permutation. This kernel need
not be the kernel of the entire permutation action: a nonidentity even permutation fixes the
sign sheet.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The based-image calculation for the sign character is derived here. -/
theorem marked_range (a : Numbering p n x) (s : ℤˣ) :
    (FundamentalGroup.mapOfEq ⟨proj, (covering hp hc).continuous⟩ (x := (labels a s).val)
      (y := x) (labels a s).property).range = (character hp a).ker := by
  ext g; rw [(covering hp hc).mem_range_mapOfEq_iff_monodromy_eq (labels a s) g,
    loop_sign hp hc, (labels a).injective.eq_iff]
  change character hp a g * s = s ↔ character hp a g = 1
  exact ⟨fun h ↦ mul_right_cancel (h.trans (one_mul s).symm), fun h ↦ by rw [h, one_mul]⟩

private lemma section_fixed {Y : Type*} [TopologicalSpace Y] {q : Y → X} (hq : IsCoveringMap q)
    (f : C(X, Y)) (hf : q ∘ f = id) (g : FundamentalGroup X x) :
    hq.monodromy g.asHom (⟨f x, congrFun hf x⟩ : (q ⁻¹' {x})) = ⟨f x, congrFun hf x⟩ := by
  obtain ⟨c⟩ := g.asHom; apply Subtype.ext
  exact (hq.monodromy_eq_apply_one (γ := c) (e := ⟨f x, congrFun hf x⟩)
    (Γ := f.comp c.toContinuousMap)
    (funext fun t ↦ congrFun hf (c t)) (congrArg f c.source)).trans (congrArg f c.target)

include hp in
theorem all_orders [PathConnectedSpace X] (a : Numbering p n x) (y : X) :
    Nonempty (Numbering p n y) :=
  ⟨a.trans (along hp (.mk (PathConnectedSpace.somePath x y)))⟩

private lemma marked_section [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (a : Numbering p n x) (s : ℤˣ) (all : ∀ g, character hp a g = 1) :
    ∃ f : C(X, Space p n), f x = (labels a s).val ∧ proj ∘ f = id := by
  let h := covering hp (all_orders hp a)
  apply (h.exists_lift_iff_range_map_le (f := ContinuousMap.id X) (a₀ := x)
    (e₀ := (labels a s).val) (labels a s).property).mpr
  intro g _
  exact (marked_range hp (all_orders hp a) a s).ge (show g ∈ (character hp a).ker from all g)

theorem section_iff [PathConnectedSpace X] [LocallyPathConnectedSpace X] (a : Numbering p n x) :
    (∃ f : C(X, Space p n), proj ∘ f = id) ↔ ∀ g, character hp a g = 1 := by
  let hc := all_orders hp a
  let h := covering hp hc
  constructor
  · rintro ⟨f, hf⟩ g; have he := section_fixed h f hf g
    obtain ⟨t, ht⟩ := (labels a).surjective ⟨f x, congrFun hf x⟩; rw [← ht, loop_sign hp hc] at he
    exact mul_right_cancel ((labels a).injective he |>.trans (one_mul t).symm)
  · intro all; obtain ⟨f, _, hf⟩ := marked_section hp a 1 all
    exact ⟨f, hf⟩

/-- **A sign double cover splits exactly when all sheet permutations are even.**

For a finite covering of a path-connected, locally path-connected base, its sign double cover is
homeomorphic over the base to $X\times\{+1,-1\}$ if and only if every based loop induces an even
permutation of the original fiber. Equivalently it has a continuous section. Evenness is
unaffected by the initial ordering. The test concerns the original sheet action, not path
connectedness of the original total space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The parity specialization of the double-cover splitting criterion is derived here. -/
theorem split_iff [PathConnectedSpace X] [LocallyPathConnectedSpace X] (a : Numbering p n x) :
    (∃ e : X × ℤˣ ≃ₜ Space p n, proj ∘ e = Prod.fst) ↔ ∀ g, character hp a g = 1 := by
  let hc := all_orders hp a
  let h := covering hp hc
  constructor
  · rintro ⟨e, he⟩; apply (section_iff hp a).mp
    exact ⟨⟨fun x ↦ e (x, 1), e.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      funext fun x ↦ congrFun he (x, 1)⟩
  · intro all
    choose f fx hf using fun s ↦ marked_section hp a s all
    let map (v : X × ℤˣ) := f v.2 v.1
    have inj (y : X) : Injective (fun s ↦ map (y, s)) := by
      intro s t eq
      have same := h.eq_of_comp_eq (f s).continuous (f t).continuous
        ((hf s).trans (hf t).symm) y eq
      exact (labels a).injective (Subtype.ext ((fx s).symm.trans ((congrFun same x).trans (fx t))))
    have bi : Bijective map := by
      constructor
      · rintro ⟨v, s⟩ ⟨w, t⟩ eq
        obtain rfl : v = w := (congrFun (hf s) v).symm.trans
          ((congrArg proj eq).trans (congrFun (hf t) w))
        exact congrArg (Prod.mk v) (inj v eq)
      · intro z; let b := (hc (proj z)).some
        let idx (s : ℤˣ) := (labels b).symm ⟨map (proj z, s), congrFun (hf s) _⟩
        have hi : Injective idx := fun _ _ eq ↦
          inj (proj z) (congrArg Subtype.val ((labels b).symm.injective eq))
        obtain ⟨s, hs⟩ := (Finite.surjective_of_injective hi) ((labels b).symm ⟨z, rfl⟩)
        exact ⟨(proj z, s), congrArg Subtype.val ((labels b).symm.injective hs)⟩
    have ho (s : ℤˣ) : IsOpenMap (f s) := by
      have hi : IsLocalHomeomorph (proj ∘ f s) := hf s ▸ (Homeomorph.refl X).isLocalHomeomorph
      exact (IsLocalHomeomorph.of_comp hi h.isLocalHomeomorph (f s).continuous).isOpenMap
    let e := (Equiv.ofBijective map bi).toHomeomorphOfContinuousOpen
      (continuous_prod_of_discrete_right.mpr fun s ↦ (f s).continuous)
      (isOpenMap_prod_of_discrete_right.mpr ho)
    exact ⟨e, funext fun v ↦ congrFun (hf v.2) v.1⟩

/-- **An odd monodromy loop connects the two sign sheets.**

Over a path-connected base the sign double cover of a fixed finite-degree cover is
path-connected if and only if some loop based at a chosen point induces an odd permutation of
the original sheets. Such a lift joins the two sign choices there; lifting paths from the base
point then reaches every sheet over every other point. This path-connectedness test does not
require local path connectivity.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The criterion using a loop of odd sign is derived here. -/
theorem pathConnected_iff [PathConnectedSpace X] (a : Numbering p n x) :
    PathConnectedSpace (Space p n) ↔ ∃ g, character hp a g = -1 := by
  let hc := all_orders hp a
  let h := covering hp hc
  constructor
  · intro conn; obtain ⟨γ, e⟩ := h.exists_monodromy_eq (labels a 1) (labels a (-1))
    let g := FundamentalGroup.fromPath γ; refine ⟨g, ?_⟩
    change h.monodromy g.asHom _ = _ at e
    rw [loop_sign hp hc a g 1, mul_one] at e
    exact (labels a).injective e
  · rintro ⟨g, odd⟩; let o := (labels a 1).val
    have first (s : ℤˣ) : Joined o (labels a s).val := by
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact Joined.refl _
      · have e := loop_sign hp hc a g 1; rw [odd, mul_one] at e
        obtain ⟨c⟩ := h.liftPathQuotient g.asHom (labels a 1)
        exact ⟨c.cast rfl (congrArg Subtype.val e).symm⟩
    have join (z : Space p n) : Joined o z := by
      let γ : Path.Homotopic.Quotient x (proj z) := .mk (PathConnectedSpace.somePath _ _)
      obtain ⟨b, hb⟩ := (h.monodromy_bijective γ).surjective (⟨z, rfl⟩ : (proj ⁻¹' {proj z}))
      obtain ⟨s, rfl⟩ := (labels a).surjective b
      refine (first s).trans ?_
      obtain ⟨c⟩ := h.liftPathQuotient γ (labels a s)
      exact ⟨c.cast rfl (congrArg Subtype.val hb).symm⟩
    exact (pathConnectedSpace_iff _).mpr ⟨⟨o⟩, fun b c ↦ (join b).symm.trans (join c)⟩

section Product
variable {D : Type*} [TopologicalSpace D] {q : D → X} (hq : IsCoveringMap q) {m k : ℕ}

abbrev common (p : E → X) (q : D → X) := p ∘ (Function.Pullback.fst (f := p) (g := q))

private def diagonal : Set.diagonal X ≃ₜ X where
  toFun z := z.val.1
  invFun x := ⟨(x, x), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property)
  right_inv _ := by rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_id).subtype_mk _

include hp hq in
theorem common_cov : IsCoveringMap (common p q) :=
  ((hp.prodMap hq).restrictPreimage (Set.diagonal X)).homeomorph_comp diagonal

private def pair {y : X} : (p ⁻¹' {y}) × (q ⁻¹' {y}) ≃ ((common p q) ⁻¹' {y}) where
  toFun z := ⟨⟨(z.1.val, z.2.val), z.1.property.trans z.2.property.symm⟩, z.1.property⟩
  invFun z := (⟨z.val.val.1, z.property⟩, ⟨z.val.val.2, z.val.property.symm.trans z.property⟩)
  left_inv _ := by rfl
  right_inv _ := by rfl

private lemma pair_transport {y : X} (γ : Path.Homotopic.Quotient x y)
    (u : (p ⁻¹' {x})) (v : (q ⁻¹' {x})) :
    (common_cov hp hq).monodromy γ (pair (u, v)) = pair (hp.monodromy γ u, hq.monodromy γ v) := by
  obtain ⟨c⟩ := γ
  let l := hp.liftPath c u.val (c.source.trans u.2.symm)
  let r := hq.liftPath c v.val (c.source.trans v.2.symm)
  let f : C(unitInterval, Function.Pullback p q) := ⟨fun t ↦ ⟨(l t, r t),
    (congrFun (hp.liftPath_lifts ..) t).trans (congrFun (hq.liftPath_lifts ..) t).symm⟩,
    (l.continuous.prodMk r.continuous).subtype_mk _⟩
  apply Subtype.ext
  exact (common_cov hp hq).monodromy_eq_apply_one (e := pair (u, v)) (γ := c) (Γ := f)
    (hp.liftPath_lifts ..) (Subtype.ext (Prod.ext (hp.liftPath_zero ..) (hq.liftPath_zero ..)))

private lemma sign_prod (s : Perm (Fin n)) (t : Perm (Fin m)) :
    Perm.sign (s.prodCongr t) = (Perm.sign s) ^ m * (Perm.sign t) ^ n := by
  have eq : s.prodCongr t = (Equiv.prodCongrLeft (fun _ : Fin m ↦ s)) *
      (Equiv.prodCongrRight (fun _ : Fin n ↦ t)) :=
    Equiv.ext fun _ ↦ rfl
  rw [eq, Perm.sign_mul, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight]; simp

def productOrder (a : Numbering p n x) (b : Numbering q m x) : Numbering (common p q) (n * m) x :=
  finProdFinEquiv.symm.trans ((a.prodCongr b).trans pair)

/-- **Sign monodromy of the fiber product of finite covers.**

Take two coverings of the same base with $n$ and $m$ sheets over a chosen point, and form their
actual fiber product with its common projection. For each based loop $g$, its permutation of the
paired sheets has sign $\chi_p(g)^m\chi_q(g)^n$, where $\chi_p,\chi_q$ are the sign characters
of the two original sheet actions. Thus the powers use the degree of the *other* cover. The
formula is independent of the numbering of the paired sheets.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 68–70, for the permutation description of covering spaces.
The fiber-product parity formula is derived here from paired transport and permutation signs. -/
theorem product_character (a : Numbering p n x) (b : Numbering q m x)
    (c : Numbering (common p q) k x) (g : FundamentalGroup X x) :
    character (common_cov hp hq) c g = (character hp a g) ^ m * (character hq b g) ^ n := by
  let s := a.symm.permCongr (hp.monodromyPerm x g); let t := b.symm.permCongr (hq.monodromyPerm x g)
  let e := ((a.prodCongr b).trans pair).symm
  refine (Perm.sign_eq_sign_of_equiv _ (s.prodCongr t) (c.trans e) ?_).trans (sign_prod s t)
  intro i
  change e (c (c.symm ((common_cov hp hq).monodromy g.asHom (c i)))) = _
  rw [Equiv.apply_symm_apply]
  change e ((common_cov hp hq).monodromy g.asHom (c i)) = (s.prodCongr t) (e (c i))
  generalize c i = z; obtain ⟨⟨u, v⟩, rfl⟩ := (pair (p := p) (q := q)).surjective z
  rw [pair_transport hp hq]
  change (a.symm _, b.symm _) = (a.symm (hp.monodromy g.asHom (a (a.symm u))),
    b.symm (hq.monodromy g.asHom (b (b.symm v))))
  simp

end Product

end SheetSign
