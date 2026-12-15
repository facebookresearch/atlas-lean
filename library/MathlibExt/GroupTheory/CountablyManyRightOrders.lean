/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Countable
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Topology.Instances.Discrete
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Order.Monoid.TypeTags

/-!
# Groups with countably infinitely many right orders (Kourovka Notebook Problem 16.51)

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026) (not read; unverified), Problem 16.51 (V. M. Kopytov, N. Ya. Medvedev).
UnsolvedMath record UM-00701243 (`KOU-16.51`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The right orders of `G` are the linear orders (as relations) invariant under right multiplication,
and the question asks whether this set can be countably infinite.

## Proof outline

A cone encodes both a right order and a left order. In a countable space of cones, independently
reversing convex jumps shows that each order has only finitely many convex subgroups. Moreover,
failure of Conrad’s inequality would give two disjoint translates inside an interval. Iterating
those translates gives nested closed sets of cones that can avoid any enumeration of the space.

Conrad’s inequality makes the maximal proper convex subgroup normal, with Archimedean quotient.
That quotient is abelian by the commutativity part of Hölder’s theorem. Two independent rational
characters would produce a different cone for every real slope; hence all nonzero rational
characters are proportional. Each order consequently contributes just one choice of sign outside
the kernel of a leading character. Induction on the number of convex subgroups handles the kernel.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CountablyManyRightOrdersKourovka16Problem51Wanted

/-- **Right orders of a group (Kourovka 16.51).** The right orders of a group $G$ are the linear
orders $\le$ on $G$ that are invariant under right multiplication: $a \le b$ implies $ac \le bc$ for
all $a, b, c \in G$. -/
def rightOrders (G : Type*) [Group G] : Set (G → G → Prop) :=
  {r | IsLinearOrder G r ∧ ∀ a b c : G, r a b → r (a * c) (b * c)}

/-- **Groups with countably infinitely many right orders (Kourovka 16.51).** The statement that
some group has a countably infinite set of right orders. -/
def existsCountablyInfinitelyRightOrderable : Prop :=
  ∃ (G : Type) (_ : Group G), (rightOrders G).Countable ∧ (rightOrders G).Infinite

open Set

/-- Nonnegative cones, encoded by characteristic functions so evaluations are clopen. -/
private def cones (G : Type*) [Group G] : Set (G → Bool) :=
  {p | (∀ x, p x = true ∨ p x⁻¹ = true) ∧
       (∀ x, x = 1 ∨ p x = false ∨ p x⁻¹ = false) ∧
       ∀ x y, p x = false ∨ p y = false ∨ p (x * y) = true}

private theorem closedCones (G : Type*) [Group G] : IsClosed (cones G) := by
  have ev (x : G) (v : Bool) : IsClosed {p : G → Bool | p x = v} :=
    isClosed_eq (continuous_apply x) continuous_const
  simp only [cones, ofPred_and, ofPred_forall, ofPred_or]
  refine (isClosed_iInter fun x => (ev x true).union (ev x⁻¹ true)).inter ?_
  refine IsClosed.inter (isClosed_iInter fun x => ?_) (isClosed_iInter fun x =>
    isClosed_iInter fun y => (ev x false).union ((ev y false).union (ev (x * y) true)))
  by_cases hx : x = 1
  · simp [hx]
  · simpa [hx] using (ev x false).union (ev x⁻¹ false)

private theorem cone_one {G : Type*} [Group G] {p : G → Bool} (hp : p ∈ cones G) : p 1 = true := by
  simpa using hp.1 1

private theorem cone_mul {G : Type*} [Group G] {p : G → Bool} (hp : p ∈ cones G)
    {x y : G} (hx : p x = true) (hy : p y = true) : p (x * y) = true := by
  simpa [hx, hy] using hp.2.2 x y

private theorem cone_antisymm {G : Type*} [Group G] {p : G → Bool} (hp : p ∈ cones G)
    {x : G} (hx : p x = true) (hi : p x⁻¹ = true) : x = 1 := by
  simpa [hx, hi] using hp.2.1 x

private def orderOfCone {G : Type*} [Group G] (p : G → Bool) (a b : G) : Prop :=
  p (b * a⁻¹) = true

private theorem orderOfCone_mem {G : Type*} [Group G] {p : G → Bool} (hp : p ∈ cones G) :
    orderOfCone p ∈ rightOrders G := by
  refine ⟨{ refl := ?_, trans := ?_, antisymm := ?_, total := ?_ }, ?_⟩
  · intro x
    simpa [orderOfCone] using cone_one hp
  · intro a b c h₁ h₂
    simpa [orderOfCone, mul_assoc] using cone_mul hp h₂ h₁
  · intro a b h₁ h₂
    have hi : p (b * a⁻¹)⁻¹ = true := by simpa [orderOfCone] using h₂
    exact (mul_inv_eq_one.mp (cone_antisymm hp h₁ hi)).symm
  · intro a b
    simpa [orderOfCone] using hp.1 (b * a⁻¹)
  · intro a b c h
    simpa [orderOfCone, mul_assoc] using h

private theorem cones_countable {G : Type*} [Group G] (hc : (rightOrders G).Countable) :
    (cones G).Countable := by
  let : Countable ↥(rightOrders G) := hc.to_subtype
  let f : cones G → rightOrders G := fun p => ⟨orderOfCone p.1, orderOfCone_mem p.2⟩
  apply Function.Injective.countable (f := f)
  intro p q he
  apply Subtype.ext
  funext x
  have hr := congrArg (fun r : rightOrders G => r.1 1 x) he
  have h : (p.1 x = true) ↔ (q.1 x = true) := by
    simpa [f, orderOfCone] using iff_of_eq hr
  cases h₁ : p.1 x <;> cases h₂ : q.1 x <;> simp_all

open scoped Classical in
private noncomputable def coneOfOrder {G : Type*} [Group G] (r : G → G → Prop) (x : G) : Bool :=
  decide (r 1 x)

private theorem coneOfOrder_mem {G : Type*} [Group G] {r : G → G → Prop} (h : r ∈ rightOrders G) :
    coneOfOrder r ∈ cones G := by
  classical
  obtain ⟨hr, hmul⟩ := h
  unfold coneOfOrder
  constructor
  · intro x
    rcases hr.total 1 x with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using hmul x 1 x⁻¹ h)
  constructor
  · intro x
    by_cases h₁ : r 1 x
    · by_cases h₂ : r 1 x⁻¹
      · exact Or.inl (hr.antisymm _ _ (by simpa using hmul 1 x⁻¹ x h₂) h₁)
      · simp [h₂]
    · simp [h₁]
  · intro x y
    by_cases hx : r 1 x <;> by_cases hy : r 1 y <;> simp_all only [decide_true, decide_false,
      Bool.true_eq_false, false_or, true_or, or_true, decide_eq_true_eq]
    exact hr.trans _ _ _ hy (by simpa using hmul 1 x y hx)

private theorem cones_nonempty {G : Type*} [Group G] (h : (rightOrders G).Nonempty) :
    (cones G).Nonempty := h.elim fun r hr => ⟨coneOfOrder r, coneOfOrder_mem hr⟩

private theorem orderOfCone_inverse {G : Type*} [Group G] {r : G → G → Prop}
    (h : r ∈ rightOrders G) : orderOfCone (coneOfOrder r) = r := by
  classical
  funext x y
  apply propext
  simp only [orderOfCone, coneOfOrder, decide_eq_true_eq]
  exact ⟨fun h' => by simpa using h.2 _ _ x h', fun h' => by simpa using h.2 _ _ x⁻¹ h'⟩

@[instance_reducible] private noncomputable def coneLeftOrder {G : Type*} [Group G]
    {p : G → Bool} (hp : p ∈ cones G) :
    LinearOrder G where
  le a b := p (a⁻¹ * b) = true
  le_refl a := by simpa using cone_one hp
  le_trans a b c hab hbc := by simpa [mul_assoc] using cone_mul hp hab hbc
  le_antisymm a b hab hba := by
    apply inv_mul_eq_one.mp
    exact cone_antisymm hp hab (by simpa using hba)
  le_total a b := by simpa using hp.1 (a⁻¹ * b)
  toDecidableLE a b := inferInstanceAs (Decidable (p (a⁻¹ * b) = true))

section Layers

variable {G : Type*} [Group G] {p : G → Bool}

/-- In a nonnegative factorization of a member of a convex subgroup, both factors belong to it. -/
private abbrev Conv (p : G → Bool) := {H : Subgroup G // ∀ ⦃x y : G⦄,
  p x = true → p y = true → x * y ∈ H → x ∈ H ∧ y ∈ H}

private def profile (p : G → Bool) (x : G) : Set (Conv p) := {H | x ∈ H.1}

@[simp] private theorem profile_inv (p : G → Bool) (x : G) : profile p x⁻¹ = profile p x := by
  ext H
  exact H.1.inv_mem_iff

private theorem orient (hp : p ∈ cones G) (x : G) : ∃ a, p a = true ∧
    ∀ H : Subgroup G, a ∈ H ↔ x ∈ H := by
  rcases hp.1 x with h | h
  · exact ⟨x, h, fun _ => Iff.rfl⟩
  · exact ⟨x⁻¹, h, fun H => H.inv_mem_iff⟩

private theorem conv_chain (hp : p ∈ cones G) (H K : Conv p) : H.1 ≤ K.1 ∨ K.1 ≤ H.1 := by
  by_contra! hn
  obtain ⟨x, hxH, hxK⟩ := Set.not_subset.mp hn.1
  obtain ⟨y, hyK, hyH⟩ := Set.not_subset.mp hn.2
  obtain ⟨a, ha, hax⟩ := orient hp x
  obtain ⟨b, hb, hby⟩ := orient hp y
  rcases hp.1 (a⁻¹ * b) with hab | hba
  · apply hxK ((hax _).mp (K.2 ha hab (by simpa using (hby _).mpr hyK)).1)
  · have hba' : p (b⁻¹ * a) = true := by simpa using hba
    exact hyH ((hby _).mp (H.2 hb hba' (by simpa using (hax _).mpr hxH)).1)

private theorem outside_profile (hp : p ∈ cones G) (H : Conv p) {a b : G}
    (ha : a ∈ H.1) (hb : b ∉ H.1) :
    profile p (a * b) = profile p b ∧ profile p (b * a) = profile p b := by
  have both (K : Conv p) : (a * b ∈ K.1 ↔ b ∈ K.1) ∧ (b * a ∈ K.1 ↔ b ∈ K.1) := by
    rcases conv_chain hp H K with h | h
    · exact ⟨K.1.mul_mem_cancel_left (h ha), K.1.mul_mem_cancel_right (h ha)⟩
    · exact ⟨iff_of_false (fun z => hb ((H.1.mul_mem_cancel_left ha).mp (h z))) (fun z => hb (h z)),
        iff_of_false (fun z => hb ((H.1.mul_mem_cancel_right ha).mp (h z))) (fun z => hb (h z))⟩
  exact ⟨Set.ext fun K => (both K).1, Set.ext fun K => (both K).2⟩

private theorem outside_pos (hp : p ∈ cones G) (H : Conv p) {a b : G}
    (ha : a ∈ H.1) (hb : b ∉ H.1) (hpos : p b = true) : p (a * b) = true ∧ p (b * a) = true := by
  constructor
  · apply (hp.1 _).resolve_right
    intro h
    exact hb (H.2 hpos h (by simpa [mul_assoc] using H.1.inv_mem ha)).1
  · apply (hp.1 _).resolve_right
    intro h
    exact hb (H.2 h hpos (by simpa [mul_assoc] using H.1.inv_mem ha)).2

open scoped Classical in
private noncomputable def flipAt (p : G → Bool) (U : Set (Set (Conv p))) (x : G) : Bool :=
  if profile p x ∈ U then p x⁻¹ else p x

private theorem flip_outside (hp : p ∈ cones G) (U : Set (Set (Conv p))) (H : Conv p) {a b : G}
    (ha : a ∈ H.1) (hb : b ∉ H.1) (hpos : flipAt p U b = true) :
    flipAt p U (a * b) = true ∧ flipAt p U (b * a) = true := by
  classical
  obtain ⟨he, he'⟩ := outside_profile hp H ha hb
  by_cases h : profile p b ∈ U
  · simp only [flipAt, he, he', ite_eq_left h, mul_inv_rev] at hpos ⊢
    exact (outside_pos hp H (H.1.inv_mem ha) (fun z => hb (H.1.inv_mem_iff.mp z)) hpos).symm
  · simp only [flipAt, he, he', ite_eq_right h] at hpos ⊢
    exact outside_pos hp H ha hb hpos

private theorem profile_pos_mul {x y : G} (Hxy : profile p x = profile p y) (hx : p x = true)
    (hy : p y = true) : profile p (x * y) = profile p x := by
  ext H
  change x * y ∈ H.1 ↔ x ∈ H.1
  exact ⟨fun h => (H.2 hx hy h).1, fun h => H.1.mul_mem h ((Hxy ▸ h : H ∈ profile p y))⟩

private theorem flip_mul (hp : p ∈ cones G) (U : Set (Set (Conv p))) (x y : G)
    (hx : flipAt p U x = true) (hy : flipAt p U y = true) : flipAt p U (x * y) = true := by
  classical
  by_cases e : profile p x = profile p y
  · by_cases h : profile p x ∈ U
    · have hi : profile p y ∈ U := e ▸ h
      have hx' : p x⁻¹ = true := by simpa [flipAt, h] using hx
      have hy' : p y⁻¹ = true := by simpa [flipAt, hi] using hy
      have he := profile_pos_mul (show profile p y⁻¹ = profile p x⁻¹ by simpa using e.symm) hy' hx'
      have he' : profile p (x * y) = profile p y := by
        simpa only [← mul_inv_rev, profile_inv] using he
      simpa only [flipAt, he', ite_eq_left hi, mul_inv_rev] using cone_mul hp hy' hx'
    · have hi : profile p y ∉ U := e ▸ h
      have hx' : p x = true := by simpa [flipAt, h] using hx
      have hy' : p y = true := by simpa [flipAt, hi] using hy
      simpa only [flipAt, profile_pos_mul e hx' hy', ite_eq_right h] using cone_mul hp hx' hy'
  · have hs : ∃ H : Conv p, ¬ (x ∈ H.1 ↔ y ∈ H.1) := by
      by_contra! h
      exact e (Set.ext h)
    obtain ⟨H, hh⟩ := hs
    by_cases ha : x ∈ H.1
    · have hb : y ∉ H.1 := fun h => hh (iff_of_true ha h)
      exact (flip_outside hp U H ha hb hy).1
    · have hb : y ∈ H.1 := by by_contra h; exact hh (iff_of_false ha h)
      exact (flip_outside hp U H hb ha hx).2

private theorem flip_cone (hp : p ∈ cones G) (U : Set (Set (Conv p))) : flipAt p U ∈ cones G := by
  classical
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · by_cases h : profile p x ∈ U
    · simpa [flipAt, h, or_comm] using hp.1 x
    · simpa [flipAt, h] using hp.1 x
  · by_cases h : profile p x ∈ U
    · simpa [flipAt, h, or_left_comm, or_comm, or_assoc] using hp.2.1 x
    · simpa [flipAt, h] using hp.2.1 x
  · by_cases hx : flipAt p U x = true <;> by_cases hy : flipAt p U y = true
    · exact Or.inr (Or.inr (flip_mul hp U x y hx hy))
    · simp_all
    · simp_all
    · simp_all

private theorem finiteLayers (hp : p ∈ cones G) (hc : (rightOrders G).Countable) :
    (profile p '' ({1}ᶜ : Set G)).Finite := by
  classical
  let L := profile p '' ({1}ᶜ : Set G)
  let encode (s : Set L) : cones G := ⟨flipAt p (Subtype.val '' s), flip_cone hp _⟩
  have inject : Function.Injective encode := by
    intro s t e
    ext l
    obtain ⟨x, hx, hl⟩ := l.2
    have sep : p x ≠ p x⁻¹ := by
      intro h
      have ht : p x = true := (hp.1 x).elim id (fun h' => h.trans h')
      exact hx (cone_antisymm hp ht (h ▸ ht))
    have ev := congrArg (fun q : cones G => q.val x) e
    have ev' : (if l ∈ s then p x⁻¹ else p x) = (if l ∈ t then p x⁻¹ else p x) := by
      simpa [encode, flipAt, hl] using ev
    by_cases hs : l ∈ s <;> by_cases ht : l ∈ t <;> simp_all
  by_contra h
  let : Infinite L := (show L.Infinite from h).to_subtype
  let : Countable (cones G) := (cones_countable hc).to_subtype
  have count : Countable (Set L) := inject.countable
  obtain ⟨enum, henum⟩ := countable_iff_exists_surjective.mp count
  let seq := Infinite.natEmbedding L
  let D := {x : L | ∃ n, seq n = x ∧ x ∉ enum n}
  obtain ⟨k, hk⟩ := henum D
  have diag : seq k ∈ D ↔ seq k ∉ enum k := by
    change (∃ n, seq n = seq k ∧ seq k ∉ enum n) ↔ _
    constructor
    · rintro ⟨j, hj, h⟩
      exact seq.injective hj ▸ h
    · exact fun h => ⟨k, rfl, h⟩
  rw [← hk] at diag
  exact not_iff_self diag.symm

private theorem finiteConvex (hp : p ∈ cones G) (hc : (rightOrders G).Countable) :
    Finite (Conv p) := by
  classical
  let L := profile p '' ({1}ᶜ : Set G)
  let : Finite L := (finiteLayers hp hc).to_subtype
  let f (H : Conv p) : Set L := {s | H ∈ s.val}
  apply Finite.of_injective f
  intro H K e
  apply Subtype.ext
  ext x
  by_cases hx : x = 1
  · simp [hx]
  · let s : L := ⟨profile p x, ⟨x, hx, rfl⟩⟩
    exact Set.ext_iff.mp e s

open scoped Classical in
private noncomputable def replaceOn (p : G → Bool) (H : Subgroup G) (q : H → Bool) (x : G) : Bool :=
  if hx : x ∈ H then q ⟨x, hx⟩ else p x

private theorem replaceOn_mem (hp : p ∈ cones G) (H : Conv p) {q : H.1 → Bool}
    (hq : q ∈ cones H.1) : replaceOn p H.1 q ∈ cones G := by
  classical
  let r := replaceOn p H.1 q
  have inside (x : H.1) : r x = q x := by simp [r, replaceOn]
  have outside (x : G) (hx : x ∉ H.1) : r x = p x := by simp [r, replaceOn, hx]
  change r ∈ cones G
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · by_cases hx : x ∈ H.1
    · let a : H.1 := ⟨x, hx⟩
      change r a.val = true ∨ r (a⁻¹ : H.1).val = true
      simpa only [inside] using hq.1 a
    · simpa only [outside x hx, outside _ (mt H.1.inv_mem_iff.mp hx)] using hp.1 x
  · by_cases hx : x ∈ H.1
    · let a : H.1 := ⟨x, hx⟩
      rcases hq.2.1 a with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl ((inside a).trans h))
      · exact Or.inr (Or.inr ((inside a⁻¹).trans h))
    · simpa only [outside x hx, outside _ (mt H.1.inv_mem_iff.mp hx)] using hp.2.1 x
  · by_cases sx : r x = true <;> by_cases sy : r y = true
    · right; right
      by_cases hx : x ∈ H.1 <;> by_cases hy : y ∈ H.1
      · let a : H.1 := ⟨x, hx⟩
        let b : H.1 := ⟨y, hy⟩
        exact (inside (a * b)).trans <|
          cone_mul hq ((inside a).symm.trans sx) ((inside b).symm.trans sy)
      · rw [outside _ (mt (H.1.mul_mem_cancel_left hx).mp hy)]
        exact (outside_pos hp H hx hy ((outside _ hy).symm.trans sy)).1
      · rw [outside _ (mt (H.1.mul_mem_cancel_right hy).mp hx)]
        exact (outside_pos hp H hy hx ((outside _ hx).symm.trans sx)).2
      · have px := (outside _ hx).symm.trans sx
        have py := (outside _ hy).symm.trans sy
        rw [outside _ (fun h => hx (H.2 px py h).1)]
        exact cone_mul hp px py
    · simp_all
    · simp_all
    · simp_all

private theorem countableConvexCones (hp : p ∈ cones G) (hc : (rightOrders G).Countable)
    (H : Conv p) : (cones H.1).Countable := by
  classical
  let : Countable (cones G) := (cones_countable hc).to_subtype
  let f (q : cones H.1) : cones G := ⟨replaceOn p H.1 q.val, replaceOn_mem hp H q.2⟩
  apply Function.Injective.countable (f := f)
  intro q q' e
  apply Subtype.ext
  funext x
  simpa [f, replaceOn] using congrArg (fun r : cones G => r.val x) e

end Layers

section Convexity

variable {G : Type*} [Group G] [LinearOrder G]

private def between (H : Subgroup G) : Prop :=
  ∀ ⦃a b x : G⦄, a ∈ H → b ∈ H → a ≤ x → x ≤ b → x ∈ H

end Convexity

private theorem convex_iff_between {G : Type*} [Group G] {p : G → Bool} (hp : p ∈ cones G)
    (H : Subgroup G) : (∀ ⦃x y : G⦄, p x = true → p y = true → x * y ∈ H → x ∈ H ∧ y ∈ H) ↔
      @between G _ (coneLeftOrder hp) H := by
  let := coneLeftOrder hp
  constructor
  · intro h a b x ha hb hl hu
    have ham : a⁻¹ * b ∈ H := H.mul_mem (H.inv_mem ha) hb
    have hx := (h (x := a⁻¹ * x) (y := x⁻¹ * b) hl hu (by simpa [mul_assoc] using ham)).1
    simpa using H.mul_mem ha hx
  · intro h x y hx hy hxy
    have h0 : (1 : G) ≤ x := by change p (1⁻¹ * x) = true; simpa using hx
    have h1 : x ≤ x * y := by change p (x⁻¹ * (x * y)) = true; simpa using hy
    have hxH := h H.one_mem hxy h0 h1
    exact ⟨hxH, (H.mul_mem_cancel_left hxH).mp hxy⟩

/-- A surjection with convex kernel carries the left order to its quotient. Cofinality of
powers modulo the kernel descends to cofinality for this quotient order. -/
private theorem orderedQuotient {D Q : Type*} [Group D] [LinearOrder D] [MulLeftMono D] [Group Q]
    (f : D →* Q) (hf : Function.Surjective f) (hker : between f.ker)
    (bounds : ∀ t : D, t ∉ f.ker → ∀ x : D, ∃ a b : ℤ, t ^ a ≤ x ∧ x ≤ t ^ b) :
    ∃ o : LinearOrder Q, letI := o; MulLeftMono Q ∧ Monotone f ∧
      ∀ t : Q, t ≠ 1 → ∀ x : Q, ∃ a b : ℤ, t ^ a ≤ x ∧ x ≤ t ^ b := by
  classical
  let s (q : Q) : Prop := ∃ u : D, f u = q ∧ 1 ≤ u
  let p (q : Q) := decide (s q)
  have total (q : Q) : s q ∨ s q⁻¹ := by
    obtain ⟨u, rfl⟩ := hf q
    rcases le_total 1 u with h | h
    · exact Or.inl ⟨u, rfl, h⟩
    · refine Or.inr ⟨u⁻¹, map_inv f u, ?_⟩
      simpa only [inv_mul_cancel, mul_one] using mul_le_mul_right h u⁻¹
  have sep (q : Q) (h : s q) (hi : s q⁻¹) : q = 1 := by
    obtain ⟨a, rfl, ha⟩ := h
    obtain ⟨b, hb, hpos⟩ := hi
    have hab : a * b ∈ f.ker := by change f (a * b) = 1; simp [hb]
    exact hker f.ker.one_mem hab ha (by simpa using mul_le_mul_right hpos a)
  have mul (x y : Q) (hx : s x) (hy : s y) : s (x * y) := by
    obtain ⟨a, rfl, ha⟩ := hx
    obtain ⟨b, rfl, hb⟩ := hy
    exact ⟨a * b, map_mul f a b, ha.trans (by simpa using mul_le_mul_right hb a)⟩
  have hp : p ∈ cones Q := by
    refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
    · simpa [p] using total x
    · by_cases h : s x
      · by_cases hi : s x⁻¹
        · exact Or.inl (sep x h hi)
        · exact Or.inr (Or.inr (by simp [p, hi]))
      · exact Or.inr (Or.inl (by simp [p, h]))
    · by_cases h : s x
      · by_cases hy : s y
        · exact Or.inr (Or.inr (by simpa [p] using mul x y h hy))
        · exact Or.inr (Or.inl (by simp [p, hy]))
      · exact Or.inl (by simp [p, h])
  let o := coneLeftOrder hp
  let := o
  have : MulLeftMono Q := ⟨fun c a b hab => by
    change p ((c * a)⁻¹ * (c * b)) = true
    simpa [mul_assoc] using (show p (a⁻¹ * b) = true from hab)⟩
  have mono : Monotone f := by
    intro a b hab
    change decide (s ((f a)⁻¹ * f b)) = true
    apply decide_eq_true
    exact ⟨a⁻¹ * b, by simp, by simpa only [inv_mul_cancel] using mul_le_mul_right hab a⁻¹⟩
  refine ⟨o, inferInstance, mono, ?_⟩
  intro t ht x
  obtain ⟨u, rfl⟩ := hf t
  obtain ⟨v, rfl⟩ := hf x
  obtain ⟨i, j, hi, hj⟩ := bounds u ht v
  exact ⟨i, j, by simpa only [map_zpow] using mono hi, by simpa only [map_zpow] using mono hj⟩

/-- In an Archimedean left order, every right translation preserves strict comparisons. -/
private theorem archRight {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]
    (bounds : ∀ t : G, t ≠ 1 → ∀ x : G, ∃ a b : ℤ, t ^ a ≤ x ∧ x ≤ t ^ b) :
    ∀ a b x : G, a < b → a * x < b * x := by
  have step (g x : G) (hg : 1 < g) : x < g * x := by
    by_contra! hn
    have descending (k : ℕ) : g ^ k * x ≤ x := by
      induction k with
      | zero => simp
      | succ k ih =>
        simpa only [pow_succ', mul_assoc] using (mul_le_mul_right ih g).trans hn
    obtain ⟨a, b, ha, hb⟩ := bounds g hg.ne' x
    have mono : StrictMono (fun k : ℤ => g ^ k) := by
      apply strictMono_int_of_lt_succ
      intro k
      simpa only [zpow_add, zpow_one, mul_one] using mul_lt_mul_right hg (g ^ k)
    let n := (b - a + 1).toNat
    have gt : b < (n : ℤ) + a := by dsimp [n]; omega
    have hh := (mul_le_mul_right ha (g ^ n)).trans ((descending n).trans hb)
    exact (mono gt).not_ge (by simpa only [zpow_add, zpow_natCast] using hh)
  intro a b x h
  have hg : 1 < a⁻¹ * b := by simpa only [inv_mul_cancel] using mul_lt_mul_right h a⁻¹
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using
    mul_lt_mul_right (step (a⁻¹ * b) x hg) a

/-- The elementary commutativity part of Hölder's theorem. A least positive element generates
an Archimedean group. Otherwise bound each product between powers of the same small element. -/
private theorem archComm {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]
    (hb : ∀ t : G, t ≠ 1 → ∀ x : G, ∃ a b : ℤ, t ^ a ≤ x ∧ x ≤ t ^ b) :
    ∀ x y : G, x * y = y * x := by
  classical
  have transR (z : G) : StrictMono (fun x : G => x * z) := fun _ _ e => archRight hb _ _ z e
  have whole (u : G) (hu : 1 < u) (x : G) : ∃ i : ℤ, u ^ i ≤ x ∧ x < u ^ (i + 1) := by
    have sm : StrictMono (fun k : ℤ => u ^ k) := by
      apply strictMono_int_of_lt_succ
      intro k
      simpa only [zpow_add, zpow_one, mul_one] using mul_lt_mul_right hu (u ^ k)
    obtain ⟨a, b, ha, hh⟩ := hb u hu.ne' x
    have ok : ∃ n : ℕ, x < u ^ (a + (n : ℤ)) := by
      refine ⟨(b - a + 1).toNat, hh.trans_lt (sm ?_)⟩
      omega
    let n := Nat.find ok
    have upper : x < u ^ (a + (n : ℤ)) := Nat.find_spec ok
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
      intro hz
      rw [hz] at upper
      simp only [Nat.cast_zero, add_zero] at upper
      exact ha.not_gt upper)
    refine ⟨a + k, le_of_not_gt (Nat.find_min ok (show k < n by omega)), ?_⟩
    simpa only [hk, Nat.cast_succ, ← add_assoc] using upper
  by_cases least : ∃ u : G, 1 < u ∧ ∀ v : G, 1 < v → u ≤ v
  · obtain ⟨u, hu, hleast⟩ := least
    have gen (x : G) : ∃ i : ℤ, x = u ^ i := by
      obtain ⟨i, hi, hup⟩ := whole u hu x
      refine ⟨i, le_antisymm ?_ hi⟩
      by_contra! hx
      have hv : 1 < (u ^ i)⁻¹ * x := by
        simpa only [inv_mul_cancel] using mul_lt_mul_right hx (u ^ i)⁻¹
      have contra := mul_le_mul_right (hleast _ hv) (u ^ i)
      exact hup.not_ge (by simpa only [mul_inv_cancel_left, zpow_add, zpow_one] using contra)
    intro x y
    obtain ⟨i, rfl⟩ := gen x
    obtain ⟨j, rfl⟩ := gen y
    rw [← zpow_add, ← zpow_add, add_comm]
  · have small (c : G) (hc : 1 < c) : ∃ u : G, 1 < u ∧ u * u ≤ c := by
      have nex : ¬ ∀ v : G, 1 < v → c ≤ v := fun h => least ⟨c, hc, h⟩
      push Not at nex
      obtain ⟨b, hbpos, hbc⟩ := nex
      have hpos : 1 < b⁻¹ * c := by simpa only [inv_mul_cancel] using mul_lt_mul_right hbc b⁻¹
      let u := min b (b⁻¹ * c)
      refine ⟨u, lt_min hbpos hpos, ?_⟩
      calc
        u * u ≤ b * u := (transR u).monotone (min_le_left ..)
        _ ≤ b * (b⁻¹ * c) := mul_le_mul_right (min_le_right ..) b
        _ = c := mul_inv_cancel_left ..
    have swap (x y : G) : x * y ≤ y * x := by
      by_contra! h
      let c := x * y * (y * x)⁻¹
      have hc : 1 < c := by simpa only [mul_inv_cancel] using transR ((y * x)⁻¹) h
      obtain ⟨u, hu, hsmall⟩ := small c hc
      obtain ⟨i, hi, hi'⟩ := whole u hu x
      obtain ⟨j, hj, hj'⟩ := whole u hu y
      have hi2 : x * y < u ^ (i + 1) * u ^ (j + 1) :=
        (transR y hi').trans (mul_lt_mul_right hj' _)
      have hlow : u ^ j * u ^ i ≤ y * x :=
        ((transR _).monotone hj).trans (mul_le_mul_right hi _)
      have eq : u ^ (i + 1) * u ^ (j + 1) = (u * u) * (u ^ j * u ^ i) := by
        rw [← zpow_add, ← zpow_add, show u * u = u ^ (2 : ℤ) by simp [pow_two], ← zpow_add]
        congr 1
        omega
      have hf : x * y < (u * u) * (y * x) := (hi2.trans_eq eq).trans_le (mul_le_mul_right hlow _)
      exact hsmall.not_gt (by simpa only [c, mul_inv_cancel_right] using transR ((y * x)⁻¹) hf)
    exact fun x y => le_antisymm (swap x y) (swap y x)

section Lifting

variable {G K : Type*} [Group G] [Group K]

open scoped Classical in
/-- Pull back the order on the image, using the original order to break ties in the kernel. -/
private noncomputable def liftCone (f : G →* K) (p : G → Bool) (q : K → Bool) (x : G) : Bool :=
  if f x = 1 then p x else q (f x)

private lemma liftCone_mem (f : G →* K) {p : G → Bool} (hp : p ∈ cones G)
    {q : K → Bool} (hq : q ∈ cones K) : liftCone f p q ∈ cones G := by
  classical
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · by_cases h : f x = 1
    · simpa [liftCone, h] using hp.1 x
    · simpa [liftCone, h] using hq.1 (f x)
  · by_cases h : f x = 1
    · simpa [liftCone, h] using hp.2.1 x
    · rcases (hq.2.1 (f x)).resolve_left h with hq' | hq'
      · exact Or.inr (Or.inl (by simp [liftCone, h, hq']))
      · exact Or.inr (Or.inr (by simp [liftCone, h, hq']))
  · by_cases hx : f x = 1 <;> by_cases hy : f y = 1
    · simpa [liftCone, hx, hy] using hp.2.2 x y
    · cases h : q (f y) <;> simp [liftCone, hx, hy, h]
    · cases h : q (f x) <;> simp [liftCone, hx, hy, h]
    · by_cases hp₁ : q (f x) = true <;> by_cases hp₂ : q (f y) = true
      · have hxy : f x * f y ≠ 1 := by
          intro h
          have e : (f x)⁻¹ = f y := by simpa using congrArg ((f x)⁻¹ * ·) h.symm
          exact hx (cone_antisymm hq hp₁ (e.symm ▸ hp₂))
        simp [liftCone, hx, hy, hxy, cone_mul hq hp₁ hp₂]
      · simp_all [liftCone]
      · simp_all [liftCone]
      · simp_all [liftCone]

private lemma countableImageCones (f : G →* K) (hf : Function.Surjective f)
    {p : G → Bool} (hp : p ∈ cones G) (hc : (cones G).Countable) : (cones K).Countable := by
  classical
  let : Countable (cones G) := hc.to_subtype
  let F (q : cones K) : cones G := ⟨liftCone f p q.1, liftCone_mem f hp q.2⟩
  apply Function.Injective.countable (f := F)
  intro q r eq
  apply Subtype.ext
  funext y
  by_cases hy : y = 1
  · subst y
    exact (cone_one q.2).trans (cone_one r.2).symm
  · obtain ⟨x, rfl⟩ := hf y
    simpa [F, liftCone, hy] using congrArg (fun s : cones G => s.val x) eq

end Lifting

section Separation

/-- A countable compact space cannot contain nonempty closed sets which can always be
refined so as to avoid any specified point. -/
private lemma noRefiningFamily {X T : Type*} [TopologicalSpace X] [CompactSpace X]
    [Countable X] (start : T) (K : T → Set X) (hn : ∀ t, (K t).Nonempty)
    (hc : ∀ t, IsClosed (K t)) (refineAway : ∀ t x, ∃ s, K s ⊆ K t ∧ x ∉ K s) : False := by
  classical
  let : Nonempty X := ⟨(hn start).choose⟩
  obtain ⟨e, he⟩ := countable_iff_exists_surjective.mp (inferInstance : Countable X)
  let seq : ℕ → T := Nat.rec start fun n t => (refineAway t (e n)).choose
  have step (n : ℕ) : K (seq (n + 1)) ⊆ K (seq n) ∧ e n ∉ K (seq (n + 1)) :=
    (refineAway (seq n) (e n)).choose_spec
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (K ∘ seq) (fun n => (step n).1) (fun n => hn _) (hc _).isCompact (fun n => hc _)
  obtain ⟨n, rfl⟩ := he x
  exact (step n).2 (mem_iInter.mp hx (n + 1))

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]

open scoped Classical in
private noncomputable def atPoint (z : G) (g : G) : Bool := decide (z ≤ g * z)

private lemma atPoint_mem (z : G) : atPoint z ∈ cones G := by
  classical
  have neg (x : G) : z ≤ x⁻¹ * z ↔ x * z ≤ z := by
    simp
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · simpa only [atPoint, decide_eq_true_eq, neg] using le_total z (x * z)
  · by_cases h : z ≤ x * z
    · by_cases h' : z ≤ x⁻¹ * z
      · exact Or.inl (mul_right_cancel ((le_antisymm ((neg x).mp h') h).trans (one_mul z).symm))
      · simp [atPoint, h']
    · simp [atPoint, h]
  · by_cases hx : z ≤ x * z <;> by_cases hy : z ≤ y * z
    · exact Or.inr (Or.inr (by simpa [atPoint, mul_assoc] using hx.trans (mul_le_mul_right hy x)))
    · simp [atPoint, hy]
    · simp [atPoint, hx]
    · simp [atPoint, hx]

/-- Two disjoint translates strictly inside an interval generate a binary tree of orders.
A third translate between the two is a group element whose sign separates the two branches. -/
private lemma noIntervalFork (hc : (cones G).Countable) (I : Set G) (hI : I.Nonempty)
    (l c r : G) (left : ∀ z ∈ I, l * z ∈ I) (right : ∀ z ∈ I, r * z ∈ I)
    (lc : ∀ u ∈ I, ∀ v ∈ I, l * u < c * v)
    (cr : ∀ u ∈ I, ∀ v ∈ I, c * u < r * v) : False := by
  classical
  let : CompactSpace (cones G) := isCompact_iff_compactSpace.mp (closedCones G).isCompact
  let : Countable (cones G) := hc.to_subtype
  let pt (z : G) : cones G := ⟨atPoint z, atPoint_mem z⟩
  let S (w : G) : Set (cones G) := (fun z => pt (w * z)) '' I
  let K (w : G) := closure (S w)
  apply noRefiningFamily (1 : G) K (fun w => (hI.image _).mono subset_closure)
    (fun _ => isClosed_closure)
  intro w q
  let g := w * c * w⁻¹
  have desc (a : G) (ha : ∀ z ∈ I, a * z ∈ I) : K (w * a) ⊆ K w := by
    apply closure_mono
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨a * z, ha _ hz, by simp [mul_assoc]⟩
  have keep (a : G) (b : Bool) (hs : ∀ z ∈ I, atPoint ((w * a) * z) g = b) :
      K (w * a) ⊆ {u : cones G | u.val g = b} := by
    apply closure_minimal _
      (isClosed_eq ((continuous_apply g).comp continuous_subtype_val) continuous_const)
    rintro _ ⟨z, hz, rfl⟩
    exact hs z hz
  cases hq : q.val g with
  | false =>
    refine ⟨w * l, desc l left, fun h => Bool.noConfusion (hq.symm.trans (keep l true ?_ h))⟩
    intro z hz
    have h := mul_lt_mul_right (lc z hz (l * z) (left z hz)) w
    simpa [atPoint, g, mul_assoc] using h.le
  | true =>
    refine ⟨w * r, desc r right, fun h => Bool.noConfusion (hq.symm.trans (keep r false ?_ h))⟩
    intro z hz
    have h := mul_lt_mul_right (cr (r * z) (right z hz) z hz) w
    simpa [atPoint, g, mul_assoc] using h.not_ge

/-- Every left order is uniformly Conradian if the space of orders is countable. Indeed,
`f * g² ≤ g` would compress `[1,g²]` into the two successive intervals `f I` and `g * f I`. -/
private lemma allConrad (hc : (cones G).Countable) {f g : G} (hf : 1 < f) (hg : 1 < g) :
    g < f * g ^ 2 := by
  by_contra! h
  have strict : f * g ^ 2 < g := lt_of_le_of_ne h fun eq => by
    have ef : f * g = 1 := mul_right_cancel
      (show (f * g) * g = 1 * g by simpa [pow_two, mul_assoc] using eq)
    have hgf : f < f * g := by simpa using mul_lt_mul_right hg f
    exact (hf.trans hgf).ne' ef
  let I := Set.Icc 1 (g ^ 2)
  have gh : g < g ^ 2 := by simpa [pow_two] using mul_lt_mul_right hg g
  have low (z : G) (hz : z ∈ I) : 1 < f * z ∧ f * z < g :=
    ⟨hf.trans_le (by simpa using mul_le_mul_right hz.1 f),
      (mul_le_mul_right hz.2 f).trans_lt strict⟩
  let b := g * f
  have high (z : G) (hz : z ∈ I) : g < b * z ∧ b * z < g ^ 2 := by
    obtain ⟨h₁, h₂⟩ := low z hz
    exact ⟨by simpa [b, mul_assoc] using mul_lt_mul_right h₁ g,
      by simpa [b, pow_two, mul_assoc] using mul_lt_mul_right h₂ g⟩
  have L (z : G) (hz : z ∈ I) : f * z ∈ I := ⟨(low z hz).1.le, (low z hz).2.le.trans gh.le⟩
  have R (z : G) (hz : z ∈ I) : b * z ∈ I := ⟨(hg.trans (high z hz).1).le, (high z hz).2.le⟩
  apply noIntervalFork hc I ⟨1, le_rfl, (hg.trans gh).le⟩ (f * f) (f * b) b
  · intro z hz; simpa [mul_assoc] using L _ (L z hz)
  · exact R
  · intro u hu v hv
    simpa [mul_assoc] using mul_lt_mul_right ((low u hu).2.trans (high v hv).1) f
  · intro u hu v hv
    simpa [mul_assoc] using (low _ (R u hu)).2.trans (high v hv).1

end Separation

section Uniform

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]

private lemma weakConrad (hc : (cones G).Countable)
    {f g : G} (hf : 1 ≤ f) (hg : 1 ≤ g) : g ≤ f * g ^ 2 := by
  rcases hf.eq_or_lt with e | h
  · simpa [← e, pow_two] using mul_le_mul_right hg g
  rcases hg.eq_or_lt with e | k
  · simpa [← e] using hf
  exact (allConrad hc h k).le

private lemma slideRight (hc : (cones G).Countable)
    {x u v : G} (h : x ≤ u) (hv : 1 ≤ v) : x * v ≤ u * v ^ 2 := by
  have hx : 1 ≤ x⁻¹ * u := by simpa using mul_le_mul_right h x⁻¹
  simpa [← mul_assoc] using mul_le_mul_right (weakConrad hc hx hv) x

private def box (t x : G) : Prop := ∃ n : ℕ, (t ^ n)⁻¹ ≤ x ∧ x ≤ t ^ n

private lemma powerSigns {t : G} (ht : 1 ≤ t) (n : ℕ) : 1 ≤ t ^ n ∧ (t ^ n)⁻¹ ≤ 1 := by
  have h : 1 ≤ t ^ n := Left.one_le_pow_of_le ht n
  exact ⟨h, by simpa using mul_le_mul_right h (t ^ n)⁻¹⟩

private lemma boxMul (hc : (cones G).Countable)
    {t x y : G} (ht : 1 ≤ t) {n m : ℕ}
    (hx : (t ^ n)⁻¹ ≤ x ∧ x ≤ t ^ n) (hy : (t ^ m)⁻¹ ≤ y ∧ y ≤ t ^ m) :
    (t ^ (n + 2 * m))⁻¹ ≤ x * y ∧ x * y ≤ t ^ (n + 2 * m) := by
  have hu := (mul_le_mul_right hy.2 x).trans (slideRight hc hx.2 (powerSigns ht m).1)
  have lower : (t ^ n)⁻¹ * ((t ^ m)⁻¹) ^ 2 ≤ x * (t ^ m)⁻¹ :=
    @slideRight Gᵒᵈ _ _ _ hc x (t ^ n)⁻¹ (t ^ m)⁻¹ hx.1 (powerSigns ht m).2
  have hl := lower.trans (mul_le_mul_right hy.1 x)
  constructor
  · simpa only [show n + 2 * m = (m + m) + n by omega, pow_add, mul_inv_rev, pow_two] using hl
  · simpa [pow_add, two_mul, pow_two, mul_assoc] using hu

private lemma boxInv (hc : (cones G).Countable)
    {t x : G} (ht : 1 ≤ t) {n : ℕ} (hx : (t ^ n)⁻¹ ≤ x ∧ x ≤ t ^ n) : box t x⁻¹ := by
  let u := t ^ n
  have a : 1 ≤ u * x := by simpa [u] using mul_le_mul_right hx.1 u
  have b : u⁻¹ * x ≤ 1 := by simpa [u] using mul_le_mul_right hx.2 u⁻¹
  have hi : u ≤ (u * x) * u ^ 2 := weakConrad hc a (powerSigns ht n).1
  have lo : (u⁻¹ * x) * (u⁻¹) ^ 2 ≤ u⁻¹ :=
    @weakConrad Gᵒᵈ _ _ _ hc (u⁻¹ * x) u⁻¹ b (powerSigns ht n).2
  have hi' : 1 ≤ x * u ^ 2 := by simpa [mul_assoc] using mul_le_mul_right hi u⁻¹
  have lo' : x * (u⁻¹) ^ 2 ≤ 1 := by simpa [mul_assoc] using mul_le_mul_right lo u
  refine ⟨n + n, ?_, ?_⟩
  · simpa [u, pow_add, pow_two] using mul_le_mul_right lo' x⁻¹
  · simpa [u, pow_add, pow_two] using mul_le_mul_right hi' x⁻¹

private def boxGroup (hc : (cones G).Countable)
    (t : G) (ht : 1 ≤ t) : Subgroup G where
  carrier := {x | box t x}
  one_mem' := ⟨0, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨_, boxMul hc ht hn hm⟩
  inv_mem' := by
    rintro x ⟨n, hn⟩
    exact boxInv hc ht hn

private lemma boxBetween (hc : (cones G).Countable)
    {t : G} (ht : 1 ≤ t) : between (boxGroup hc t ht) := by
  rintro a b x ⟨n, hn, -⟩ ⟨m, -, hm⟩ ha hb
  have hi : (t ^ (n + m))⁻¹ ≤ (t ^ n)⁻¹ := by
    have h := mul_le_mul_right (powerSigns ht m).2 (t ^ n)⁻¹
    simpa only [add_comm n m, pow_add, mul_inv_rev, mul_one] using h
  exact ⟨n + m, hi.trans (hn.trans ha), (hb.trans hm).trans (pow_right_monotone ht (by omega))⟩

/-- If the group has at most countably many orders, then in a maximal convex jump
any positive element outside the bottom subgroup has cofinal powers. -/
private lemma cofinalBox (hc : (cones G).Countable)
    {H : Subgroup G} (maximal : ∀ J : Subgroup G, between J → ¬ J ≤ H → J = ⊤)
    {t : G} (ht : 1 ≤ t) (out : t ∉ H) (x : G) : box t x := by
  have ht' : t ∈ boxGroup hc t ht := ⟨1, (by simpa using (powerSigns ht 1).2.trans ht), by simp⟩
  have he := maximal _ (boxBetween hc ht) (fun h => out (h ht'))
  exact (show x ∈ boxGroup hc t ht by rw [he]; trivial)

private lemma maximalNormal (hc : (cones G).Countable)
    {H : Subgroup G} (conv : between H)
    (maximal : ∀ J : Subgroup G, between J → ¬ J ≤ H → J = ⊤) : H.Normal := by
  constructor
  intro c hmem d
  have pos (c : G) (hcH : c ∈ H) (hz : 1 ≤ d * c * d⁻¹) : d * c * d⁻¹ ∈ H := by
    let z := d * c * d⁻¹
    change z ∈ H
    by_contra hout
    have zpos : 1 < z := lt_of_le_of_ne hz (fun eq => hout (eq ▸ H.one_mem))
    obtain ⟨n, hn⟩ := cofinalBox hc maximal hz hout d
    obtain ⟨m, hm⟩ := cofinalBox hc maximal hz hout d⁻¹
    let k := n + 2 * 1 + 2 * m
    have bound (j : ℕ) : z ^ j ≤ z ^ k := by
      have upper : c ^ j ≤ z := le_of_not_gt fun bad =>
        hout (conv H.one_mem (H.pow_mem hcH j) hz bad.le)
      have lower : z⁻¹ ≤ c ^ j := le_of_not_gt fun bad => hout (H.inv_mem_iff.mp
        (conv (H.pow_mem hcH j) H.one_mem bad.le
          (by simpa only [pow_one] using (powerSigns (t := z) hz 1).2)))
      have hcbox : (z ^ 1)⁻¹ ≤ c ^ j ∧ c ^ j ≤ z ^ 1 := by simpa using And.intro lower upper
      have h := (boxMul hc hz (boxMul hc hz hn hcbox) hm).2
      simpa only [z, ← MulAut.conj_apply, ← map_pow] using h
    have gt : z ^ k < z ^ (k + 1) := by simpa [pow_succ] using mul_lt_mul_right zpos (z ^ k)
    exact gt.not_ge (bound (k + 1))
  rcases le_total 1 (d * c * d⁻¹) with h | h
  · exact pos c hmem h
  · have hi : 1 ≤ (d * c * d⁻¹)⁻¹ := by
      simpa only [inv_mul_cancel, mul_one] using mul_le_mul_right h (d * c * d⁻¹)⁻¹
    simpa [mul_assoc] using H.inv_mem (pos c⁻¹ (H.inv_mem hmem) (by simpa [mul_assoc] using hi))

end Uniform

section Characters

/-- Two real characters with independent values distinguish a continuum of orderings, by
ordering first by a linear combination and then by the original cone on its kernel. -/
private lemma noIndependentCharacters {G : Type*} [Group G] {p : G → Bool} (hp : p ∈ cones G)
    (hc : (cones G).Countable) (F J : Additive G →+ ℝ) (x y : G)
    (fx : F (.ofMul x) = 1) (fy : F (.ofMul y) = 0)
    (jx : J (.ofMul x) = 0) (jy : J (.ofMul y) = 1) : False := by
  classical
  let q : Multiplicative ℝ → Bool := atPoint (1 : Multiplicative ℝ)
  have hq : q ∈ cones _ := atPoint_mem _
  let score (a : ℝ) : Additive G →+ ℝ := F + a • J
  let order (a : ℝ) : cones G :=
    ⟨liftCone (score a).toMultiplicativeRight p q, liftCone_mem _ hp hq⟩
  have ev (a : ℝ) (u : G) (ne : score a (.ofMul u) ≠ 0) :
      (order a).val u = decide (0 ≤ score a (.ofMul u)) := by
    change (if Multiplicative.ofAdd (score a (.ofMul u)) = 1 then p u else _) = _
    rw [ite_eq_right (show Multiplicative.ofAdd (score a (.ofMul u)) ≠ 1 from ne)]
    simp only [q, atPoint, mul_one]
    rfl
  have sep (a b : ℝ) (hab : a < b) : order a ≠ order b := by
    obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    let u := x ^ (-r.num) * y ^ r.den
    have den : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
    have val (t : ℝ) : score t (.ofMul u) = -(r.num : ℝ) + t * r.den := by
      simp [score, u, fx, fy,
        jx, jy, zsmul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    rw [Rat.cast_def, lt_div_iff₀ den] at har
    rw [Rat.cast_def, div_lt_iff₀ den] at hrb
    have lo : score a (.ofMul u) < 0 := by rw [val]; linarith
    have hi : 0 < score b (.ofMul u) := by rw [val]; linarith
    intro eq
    have e := congrArg (fun s : cones G => s.val u) eq
    rw [ev _ _ lo.ne, ev _ _ hi.ne'] at e
    simp [lo.not_ge, hi.le] at e
  have inject : Function.Injective order := fun a b eq => le_antisymm
    (le_of_not_gt (fun h => sep b a h eq.symm)) (le_of_not_gt (fun h => sep a b h eq))
  let : Countable (cones G) := hc.to_subtype
  exact not_countable (α := ℝ) inject.countable

/-- A nonzero rational character on a cyclic subgroup of an abelian group extends across
that group, by divisibility of the rationals. -/
private lemma unitCharacter {A : Type*} [CommGroup A] (x : A)
    (hx : Function.Injective (fun n : ℤ => x ^ n)) :
    ∃ f : Additive A →+ ℚ, f (.ofMul x) = 1 := by
  let i : ℤ →+ Additive A :=
    { toFun := fun n => .ofMul (x ^ n)
      map_zero' := by simp
      map_add' := fun m n => by simp [zpow_add] }
  obtain ⟨f, h⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom
    i (fun a b e => hx (congrArg Additive.toMul e)) (Int.castAddHom ℚ)
  refine ⟨f, ?_⟩
  simpa [i] using DFunLike.congr_fun h (1 : ℤ)

/-- If the group admits an order and has at most countably many orders, all nonzero
rational characters on the group have the same kernel. -/
private lemma characterKernel {G : Type*} [Group G] {p : G → Bool} (hp : p ∈ cones G)
    (hc : (cones G).Countable) (f g : Additive G →+ ℚ) {x y : G}
    (hf : f (.ofMul x) ≠ 0) (hy : f (.ofMul y) = 0) : g (.ofMul y) = 0 := by
  by_contra bad
  let F := (Rat.castHom ℝ).toAddMonoidHom.comp f
  let J := (Rat.castHom ℝ).toAddMonoidHom.comp g
  let a := Additive.ofMul x
  let b := Additive.ofMul y
  have fa : F a ≠ 0 := by simpa [F, a] using hf
  have fb : F b = 0 := by simp [F, b, hy]
  have jb : J b ≠ 0 := by simpa [J, b] using bad
  let U : Additive G →+ ℝ := (F a)⁻¹ • F
  have ux : U a = 1 := by simp [U, smul_eq_mul, fa]
  have uy : U b = 0 := by simp [U, fb]
  let V : Additive G →+ ℝ := (J b)⁻¹ • (J - J a • U)
  apply noIndependentCharacters hp hc U V x y ux uy
  · change V a = 0
    simp [V, ux, smul_eq_mul]
  · change V b = 1
    simp [V, uy, smul_eq_mul, jb]

end Characters

section Leading

variable {G : Type*} [Group G]

private lemma rightInj : Function.Injective
    (fun r : rightOrders G => (⟨coneOfOrder r.val, coneOfOrder_mem r.2⟩ : cones G)) := by
  intro a b e
  apply Subtype.ext
  exact (orderOfCone_inverse a.2).symm.trans <|
    (congrArg (fun q : cones G => orderOfCone q.1) e).trans (orderOfCone_inverse b.2)

private lemma finiteConvSub {p : G → Bool} (hp : p ∈ cones G) (hc : (cones G).Countable) :
    Finite (Conv p) := by
  let : Countable (cones G) := hc.to_subtype
  exact finiteConvex hp rightInj.countable

private lemma coneLeftMono {p : G → Bool} (hp : p ∈ cones G) :
    letI := coneLeftOrder hp; MulLeftMono G := by
  let := coneLeftOrder hp
  exact ⟨fun c a b hab => by
    change p ((c * a)⁻¹ * (c * b)) = true
    simpa [mul_assoc] using (show p (a⁻¹ * b) = true from hab)⟩

private lemma maxConv [Nontrivial G] {p : G → Bool} (hp : p ∈ cones G)
    (hc : (cones G).Countable) : ∃ H : Conv p, H.val ≠ ⊤ ∧
      ∀ J : Conv p, ¬ J.val ≤ H.val → J.val = ⊤ := by
  let : Finite (Conv p) := finiteConvSub hp hc
  let S : Set (Conv p) := {J | J.val ≠ ⊤}
  have botC : (∀ ⦃x y : G⦄, p x = true → p y = true → x * y ∈ (⊥ : Subgroup G) →
      x ∈ (⊥ : Subgroup G) ∧ y ∈ (⊥ : Subgroup G)) := by
    intro x y hx hy h
    change x * y = 1 at h
    have inv : x⁻¹ = y := by simpa using congrArg (x⁻¹ * ·) h.symm
    have e := cone_antisymm hp hx (inv.symm ▸ hy)
    simp_all
  obtain ⟨H, hH⟩ := Set.Finite.exists_maximalFor Subtype.val S S.toFinite
    ⟨⟨⊥, botC⟩, bot_ne_top⟩
  refine ⟨H, hH.prop, fun J hn => ?_⟩
  by_contra ne
  exact hn (hH.2 (show J ∈ S from ne) ((conv_chain hp H J).resolve_right hn))

private lemma positiveChar {A : Type*} [CommGroup A] [LinearOrder A] [MulLeftMono A]
    (hc : (cones A).Countable) (t : A) (ht : 1 < t) : ∃ f : Additive A →+ ℚ,
    f (.ofMul t) = 1 ∧ ∀ y : A, 1 ≤ y → 0 ≤ f (.ofMul y) := by
  let : IsOrderedMonoid A := IsOrderedMonoid.of_mulLeftMono
  obtain ⟨f, hf⟩ := unitCharacter t (zpow_right_strictMono ht).injective
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    by_contra ne
    let y := a.toMul
    have ny : y ≠ 1 := ne
    have it : Function.Injective (fun n : ℤ => y ^ n) := by
      rcases lt_or_gt_of_ne ny with h | h
      · exact (zpow_right_strictAnti h).injective
      · exact (zpow_right_strictMono h).injective
    obtain ⟨g, hg⟩ := unitCharacter y it
    have hz := characterKernel (atPoint_mem (1 : A)) hc f g (x := t) (y := y) (hf ▸ one_ne_zero) ha
    exact one_ne_zero (hg.symm.trans hz)
  refine ⟨f, hf, fun y hy => ?_⟩
  let r := f (.ofMul y)
  have ed : (r.den : ℚ) * r = r.num := by
    rw [mul_comm]
    exact (eq_div_iff (by exact_mod_cast r.den_ne_zero)).mp r.num_div_den.symm
  have e : y ^ r.den = t ^ r.num := by
    apply Additive.ofMul.injective
    apply inj
    simp only [ofMul_pow, ofMul_zpow, map_nsmul, map_zsmul, hf, nsmul_eq_mul, zsmul_eq_mul,
      mul_one]
    exact ed
  have le : t ^ (0 : ℤ) ≤ t ^ r.num := by rw [← e]; simpa using (powerSigns hy r.den).1
  exact Rat.num_nonneg.mp ((zpow_right_strictMono ht).le_iff_le.mp le)

/-- Every nontrivial ordered group with countably many cones has a nonzero, monotone rational
character. Extract it from the top convex jump of the given order. -/
private lemma leading [Nontrivial G] {p : G → Bool} (hp : p ∈ cones G) (hc : (cones G).Countable) :
    ∃ f : Additive G →+ ℚ, (∃ t : G, f (.ofMul t) ≠ 0) ∧
      ∀ x : G, p x = true → 0 ≤ f (.ofMul x) := by
  classical
  let := coneLeftOrder hp
  have : MulLeftMono G := coneLeftMono hp
  obtain ⟨C, ht, hmax⟩ := maxConv hp hc
  let H := C.val
  have cv : between H := (convex_iff_between hp H).mp C.property
  have maximal (J : Subgroup G) (hj : between J) : ¬ J ≤ H → J = ⊤ :=
    hmax ⟨J, (convex_iff_between hp J).mpr hj⟩
  have : H.Normal := maximalNormal hc cv maximal
  let Q := G ⧸ H
  let π := QuotientGroup.mk' H
  have surj : Function.Surjective π := QuotientGroup.mk'_surjective H
  have ker : π.ker = H := QuotientGroup.ker_mk' H
  have bounds (t : G) (out : t ∉ π.ker) (x : G) : ∃ i j : ℤ, t ^ i ≤ x ∧ x ≤ t ^ j := by
    rw [ker] at out
    rcases le_total 1 t with ht | ht
    · obtain ⟨n, hlo, hhi⟩ := cofinalBox hc maximal ht out x
      exact ⟨-(n : ℤ), n, by simpa using hlo, by simpa using hhi⟩
    · have ht' : 1 ≤ t⁻¹ := by simpa only [inv_mul_cancel, mul_one] using mul_le_mul_right ht t⁻¹
      obtain ⟨n, hlo, hhi⟩ := cofinalBox hc maximal ht' (mt H.inv_mem_iff.mp out) x
      exact ⟨n, -(n : ℤ), by simpa using hlo, by simpa using hhi⟩
  obtain ⟨o, leftMono, mono, cofinal⟩ := orderedQuotient π surj (ker.symm ▸ cv) bounds
  let : LinearOrder Q := o
  have : MulLeftMono Q := leftMono
  let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := archComm cofinal }
  have : Nontrivial Q := (QuotientGroup.nontrivial_iff).mpr ht
  obtain ⟨y, ny⟩ := exists_ne (1 : Q)
  have pos : ∃ t : Q, 1 < t := by
    rcases lt_or_gt_of_ne ny with h | h
    · exact ⟨y⁻¹, by simpa only [inv_mul_cancel, mul_one] using mul_lt_mul_right h y⁻¹⟩
    · exact ⟨y, h⟩
  obtain ⟨u, hu⟩ := pos
  obtain ⟨f, hf, hpos⟩ := positiveChar (countableImageCones π surj hp hc) u hu
  obtain ⟨t, et⟩ := surj u
  refine ⟨f.comp π.toAdditive, ⟨t, ?_⟩, fun x hx => ?_⟩
  · change f (.ofMul (π t)) ≠ 0
    rw [et, hf]; exact one_ne_zero
  · apply hpos (π x)
    have h : (1 : G) ≤ x := by change p (1⁻¹ * x) = true; simpa using hx
    simpa only [map_one] using mono h

end Leading

section Counting

variable {G : Type*} [Group G]

private lemma kernelConv {p : G → Bool} (f : Additive G →+ ℚ)
    (h : ∀ x : G, p x = true → 0 ≤ f (.ofMul x)) :
    ∀ ⦃x y : G⦄, p x = true → p y = true → x * y ∈ f.toMultiplicativeRight.ker →
      x ∈ f.toMultiplicativeRight.ker ∧ y ∈ f.toMultiplicativeRight.ker := by
  intro x y hx hy hz
  change f (.ofMul (x * y)) = 0 at hz
  change f (.ofMul x) = 0 ∧ f (.ofMul y) = 0
  rw [ofMul_mul, map_add] at hz
  have h₁ := h x hx
  have h₂ := h y hy
  constructor <;> linarith

private lemma forcedSign {p : G → Bool} (hp : p ∈ cones G) (f : Additive G →+ ℚ)
    (h : ∀ x : G, p x = true → 0 ≤ f (.ofMul x)) (x : G) (nz : f (.ofMul x) ≠ 0) :
    p x = true ↔ 0 < f (.ofMul x) := by
  refine ⟨fun hx => lt_of_le_of_ne (h x hx) nz.symm, fun hx => (hp.1 x).resolve_right ?_⟩
  intro hi
  have hn := h _ hi
  simp only [ofMul_inv, map_neg, Left.nonneg_neg_iff] at hn
  exact hx.not_ge hn

private lemma scalarCharacter {p : G → Bool} (hp : p ∈ cones G) (hc : (cones G).Countable)
    (f g : Additive G →+ ℚ) (t : G) (ht : f (.ofMul t) ≠ 0) :
    ∀ x : G, g (.ofMul x) = (g (.ofMul t) / f (.ofMul t)) * f (.ofMul x) := by
  let s := g (.ofMul t) / f (.ofMul t)
  let d : Additive G →+ ℚ := g - s • f
  have hdt : d (.ofMul t) = 0 := by simp [d, s, smul_eq_mul, ht]
  intro x
  have hz : d (.ofMul x) = 0 := by
    by_contra hn
    exact ht (characterKernel hp hc d f hn hdt)
  exact sub_eq_zero.mp hz

private lemma subCone {p : G → Bool} (hp : p ∈ cones G) (H : Subgroup G) :
    (fun x : H => p x) ∈ cones H := by
  refine ⟨fun x => hp.1 x, fun x => ?_, fun x y => hp.2.2 x y⟩
  rcases hp.2.1 x with e | h | h
  · exact Or.inl (Subtype.ext e)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private lemma shorter {p : G → Bool} (H : Conv p) (hne : H.val ≠ ⊤)
    [Finite (Conv p)] [Finite (Conv (fun x : H.val => p x))] :
    Nat.card (Conv (fun x : H.val => p x)) < Nat.card (Conv p) := by
  classical
  let b := fun x : H.val => p x
  let push (J : Conv b) : Conv p := ⟨J.val.map H.val.subtype, by
    intro x y hx hy hxy
    have hm := H.property hx hy (Subgroup.map_subtype_le (H := H.val) J.val hxy)
    let a : H.val := ⟨x, hm.1⟩
    let c : H.val := ⟨y, hm.2⟩
    have hin : a * c ∈ J.val := (Subgroup.mem_map_iff_mem H.val.subtype_injective).mp hxy
    obtain ⟨ha, hc⟩ := J.property (x := a) (y := c) hx hy hin
    exact ⟨Subgroup.mem_map_of_mem _ ha, Subgroup.mem_map_of_mem _ hc⟩⟩
  let : Fintype (Conv p) := Fintype.ofFinite _
  let : Fintype (Conv b) := Fintype.ofFinite _
  let top : Conv p := ⟨⊤, by intro _ _ _ _ _; exact ⟨trivial, trivial⟩⟩
  have inj : Function.Injective push := by
    intro a b e
    exact Subtype.ext (Subgroup.map_subtype_inj.mp (congrArg Subtype.val e))
  have miss : top ∉ Set.range push := by
    rintro ⟨J, e⟩
    have he : J.val.map H.val.subtype = ⊤ := congrArg Subtype.val e
    exact hne (top_unique (by rw [← he]; exact Subgroup.map_subtype_le (H := H.val) J.val))
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_of_notMem push inj miss

private lemma finiteByDepth (n : ℕ) : ∀ (G : Type) [Group G] (p : G → Bool),
    p ∈ cones G → (cones G).Countable → Nat.card (Conv p) = n → Finite (cones G) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G inst p hp hc eqn
    rcases subsingleton_or_nontrivial G with sub | nontriv
    · infer_instance
    obtain ⟨f, ⟨t, ht⟩, pos⟩ := leading hp hc
    let H : Conv p := ⟨f.toMultiplicativeRight.ker, kernelConv f pos⟩
    let r := fun x : H.val => p x
    have hr : r ∈ cones H.val := subCone hp H.val
    have ch : (cones H.val).Countable := by
      let : Countable (cones G) := hc.to_subtype
      exact countableConvexCones hp rightInj.countable H
    have proper : H.val ≠ ⊤ := by
      intro e
      exact ht (show t ∈ H.val by rw [e]; trivial)
    let : Finite (Conv p) := finiteConvSub hp hc
    let : Finite (Conv r) := finiteConvSub hr ch
    have dec : Nat.card (Conv r) < n := by simpa only [← eqn] using shorter H proper
    let : Finite (cones H.val) := ih _ dec H.val r hr ch rfl
    choose g ng pg using fun q : cones G => leading q.2 hc
    let k (q : cones G) := g q (.ofMul t) / f (.ofMul t)
    have nk (q : cones G) : k q ≠ 0 := by
      refine div_ne_zero (fun z => ?_) ht
      obtain ⟨a, ha⟩ := ng q
      exact ht (characterKernel hp hc (g q) f ha z)
    let encode (q : cones G) : cones H.val × Bool :=
      (⟨fun x => q.val x, subCone q.2 _⟩, decide (0 < k q))
    apply Finite.of_injective encode
    intro q w e
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ H.val
    · exact congrArg (fun s : cones H.val × Bool => s.1.val ⟨x, hx⟩) e
    · change f (.ofMul x) ≠ 0 at hx
      have orientation : 0 < k q ↔ 0 < k w := by
        simpa [encode] using (congrArg Prod.snd e)
      have test (v : cones G) : v.val x = true ↔ 0 < k v * f (.ofMul x) := by
        have eg := scalarCharacter hp hc f (g v) t ht x
        have nz : g v (.ofMul x) ≠ 0 := by rw [eg]; exact mul_ne_zero (nk v) hx
        rw [forcedSign v.2 (g v) (pg v) x nz, eg]
      have same : q.val x = true ↔ w.val x = true := by
        rw [test, test, mul_pos_iff, mul_pos_iff]
        have hneg : k q < 0 ↔ k w < 0 := by
          have h₁ := nk q
          have h₂ := nk w
          grind
        tauto
      cases h₁ : q.val x <;> cases h₂ : w.val x <;> simp [h₁, h₂] at same ⊢

end Counting

/--
**No group has countably infinitely many right orders.** For every group $G$, the set of right
orders on $G$ (linear orders $\le$ on $G$ such that $a \le b$ implies $ac \le bc$ for all
$a, b, c \in G$) is either finite or uncountable. That is, Kourovka Problem 16.51 has a negative
answer.

Linnell proves this for left orders, which correspond to right orders through
$a \le' b \iff b^{-1} \le a^{-1}$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026) (not read; unverified), Problem 16.51 (V. M. Kopytov, N. Ya. Medvedev);
resolution: P. A. Linnell, Bull. London Math. Soc. 43 (2011), 200-202; A. Clay, preprint,
arXiv:0909.0273 (2009); A. Navas and C. Rivas, Algebr. Geom. Topol. 9 (2009), 2079-2100, Linnell,
Theorem 1.3 (no group can be left-ordered in a countably infinite number of ways), based on A. V.
Zenkov (1997, locally indicable groups); Clay, Corollary 3.10 (the set of left orderings of any
group is finite or uncountable); the Kourovka Notebook (21st issue) marks 16.51 solved (No, there
are no such groups), https://arxiv.org/abs/0909.0273.
-/
public theorem existsCountablyInfinitelyRightOrderable_refuted :
    ¬ existsCountablyInfinitelyRightOrderable := by
  rintro ⟨G, inst, hc, hi⟩
  obtain ⟨p, hp⟩ := cones_nonempty hi.nonempty
  let : Finite (cones G) := finiteByDepth _ G p hp (cones_countable hc) rfl
  exact hi (finite_coe_iff.mp (Finite.of_injective _ rightInj))

end MathlibExt.GroupTheory.CountablyManyRightOrdersKourovka16Problem51Wanted
