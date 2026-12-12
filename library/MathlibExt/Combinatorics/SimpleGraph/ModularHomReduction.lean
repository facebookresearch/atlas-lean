/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Quotient
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Modular homomorphism counts and prime-order reductions

All graphs are simple; counting and strict size decrease concern finite graphs.
If a source quotient identifies adjacent vertices, its constrained
maps into a simple target are impossible, rather than ordinary homomorphisms from the graph
obtained by discarding the loop. Empty sources and targets are allowed.
-/
namespace SimpleGraph.ModularHom
open Function Finset
universe u v w
variable {U : Type u} {V : Type v} {W : Type w}

/-- **Bounded modular homomorphism profile.** Compare counts modulo $p$ of homomorphisms from every
simple source with $k\le n$ labeled vertices into each target. The empty source is included.

Source: John Faben and Mark Jerrum, [*The complexity of parity graph homomorphism: an initial investigation*, Definition 3.9 and Lemma 3.13, pp. 7–9](https://arxiv.org/pdf/1309.4033v1#page=7). -/
@[expose] public def SameUpTo (p n : ℕ) (H : SimpleGraph V) (K : SimpleGraph W) : Prop :=
  ∀ k ≤ n, ∀ F : SimpleGraph (Fin k), Nat.card (F →g H) ≡ Nat.card (F →g K) [MOD p]

/-- **Prime-reduced target.** For prime $p$, a target is reduced if it has no automorphism of order
$p$. This is a property of the target, independent of any choice of vertex ordering.

Source: Faben–Jerrum, [Definition 3.5 and Lemma 3.12, pp. 5–7](https://arxiv.org/pdf/1309.4033v1#page=5). -/
@[expose] public def Reduced (p : ℕ) (H : SimpleGraph V) : Prop :=
  ∀ σ : H ≃g H, orderOf σ.toEquiv ≠ p

/-- **Fixed-vertex target.** The induced graph on vertices fixed by a graph automorphism;
the entire type can be empty. This is not the quotient by the vertex orbits.

Source: Faben–Jerrum, [§3, Theorem 3.4, pp. 4–5](https://arxiv.org/pdf/1309.4033v1#page=5). -/
@[expose] public def fixedGraph {H : SimpleGraph V} (σ : H ≃g H) :
    SimpleGraph {x : V // σ x = x} := H.induce {x | σ x = x}

private instance finiteHom [Finite U] [Finite V] (F : SimpleGraph U) (H : SimpleGraph V) :
    Finite (F →g H) := Finite.of_injective (fun f : F →g H => (⇑f : U → V)) RelHom.coe_fn_injective

private def post {H : SimpleGraph V} (F : SimpleGraph U) (σ : H ≃g H) (f : F →g H) : F →g H :=
  σ.toHom.comp f

private def fixedEquiv {H : SimpleGraph V} (F : SimpleGraph U) (σ : H ≃g H) :
    (post F σ).fixedPoints ≃ (F →g fixedGraph σ) where
  toFun f := ⟨fun x => ⟨f.val x, DFunLike.congr_fun f.prop x⟩, fun edge => f.val.map_adj edge⟩
  invFun f := ⟨⟨fun x => (f x).val, fun edge => f.map_adj edge⟩, RelHom.ext fun x => (f x).prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Reduction preserves modular counts.** Postcomposition permutes the maps from $F$ into
$H$. A prime-order action has the same number of elements and fixed elements modulo $p$, and
the fixed maps are precisely the maps into the fixed-vertex induced graph.

Source: Faben–Jerrum, [Theorem 3.4, p. 5](https://arxiv.org/pdf/1309.4033v1#page=5), for arbitrary primes. -/
public theorem step_count [Finite U] [Finite V] {p : ℕ} (hp : p.Prime) (F : SimpleGraph U)
    {H : SimpleGraph V} (σ : H ≃g H) (ord : orderOf σ.toEquiv = p) :
    Nat.card (F →g H) ≡ Nat.card (F →g fixedGraph σ) [MOD p] := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (F →g H)
  have iter (k : ℕ) (f : F →g H) (x : U) : ((post F σ)^[k] f) x = (σ.toEquiv ^ k) (f x) := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply, ih, pow_succ]; rfl
  have idp : (post F σ)^[p ^ 1] = id := by
    funext f; apply RelHom.ext; intro x; rw [pow_one, iter, ← ord, pow_orderOf_eq_one]; rfl
  have eq := Equiv.Perm.card_fixedPoints_modEq idp
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr (fixedEquiv F σ)] at eq
  exact eq

private def group (H : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {f | ∀ x y, H.Adj (f x) (f y) ↔ H.Adj x y}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {f g} hf hg x y => (hf (g x) (g y)).trans (hg x y)
  inv_mem' := by intro f hf x y; simpa using (hf (f.symm x) (f.symm y)).symm

private def toAut (H : SimpleGraph V) (f : group H) : H ≃g H := ⟨f.val, f.prop _ _⟩
private def autEquiv (H : SimpleGraph V) : group H ≃ (H ≃g H) :=
  ⟨toAut H, fun σ => ⟨σ.toEquiv, fun _ _ => σ.map_adj_iff⟩, fun _ => rfl, fun _ => rfl⟩

/-- **Automorphism-group test for reducedness.** A finite target is $p$-reduced if and only
if its number of automorphisms is nonzero modulo the prime $p$.

Source: Faben–Jerrum, [Lemma 3.12, p. 7](https://arxiv.org/pdf/1309.4033v1#page=7), by Cauchy's and Lagrange's theorems. -/
public theorem reduced_iff [Finite V] {p : ℕ} (hp : p.Prime) (H : SimpleGraph V) :
    Reduced p H ↔ ¬p ∣ Nat.card (H ≃g H) := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← Nat.card_congr (autEquiv H)]; constructor
  · intro red dvd; obtain ⟨g, eq⟩ := exists_prime_orderOf_dvd_card' (G := group H) p dvd
    exact red (toAut H g) ((orderOf_injective (group H).subtype Subtype.val_injective g).trans eq)
  · intro no σ eq; apply no; let g := (autEquiv H).symm σ
    have e : orderOf g = orderOf σ.toEquiv := (orderOf_injective (group H).subtype
      Subtype.val_injective g).symm
    rw [← eq, ← e]; exact orderOf_dvd_natCard _

private lemma profile_at {p n : ℕ} {H : SimpleGraph V} {K : SimpleGraph W} (same : SameUpTo p n H K)
    [Finite U] (F : SimpleGraph U) (size : Nat.card U ≤ n) :
    Nat.card (F →g H) ≡ Nat.card (F →g K) [MOD p] := by
  classical
  let _ := Fintype.ofFinite U
  let e := F.overFinIso (n := Nat.card U) Nat.card_eq_fintype_card.symm
  rw [Nat.card_congr (e.homCongr (Iso.refl : H ≃g H)),
    Nat.card_congr (e.homCongr (Iso.refl : K ≃g K))]
  exact same _ size _

private abbrev Inj (F : SimpleGraph U) (H : SimpleGraph V) := {f : F →g H // Injective f}

private lemma surj_both {A B : Type*} [Finite A] [Finite B] (f : A → B) (g : B → A)
    (fi : Injective f) (gi : Injective g) : Surjective f :=
  ((Nat.bijective_iff_injective_and_card f).mpr ⟨fi,
    (Nat.card_le_card_of_injective f fi).antisymm (Nat.card_le_card_of_injective g gi)⟩).2

private lemma dart_inj {F : SimpleGraph U} {H : SimpleGraph V} (f : Inj F H) :
    Injective f.val.mapDart := by
  intro x y eq; apply Dart.ext _ _; exact Prod.ext (f.prop (congrArg (fun d => d.toProd.1) eq))
    (f.prop (congrArg (fun d => d.toProd.2) eq))

private noncomputable def mutualIso [Finite U] [Finite V] {F : SimpleGraph U} {H : SimpleGraph V}
    (f : Inj F H) (g : Inj H F) : F ≃g H := by
  classical
  let _ := Fintype.ofFinite U; let _ := Fintype.ofFinite V
  have onto := surj_both f.val.mapDart g.val.mapDart (dart_inj f) (dart_inj g)
  refine RelIso.ofBijective f.val ⟨f.prop, surj_both f.val g.val f.prop g.prop⟩
    fun x y => ⟨?_, f.val.map_adj⟩
  intro edge; obtain ⟨d, eq⟩ := onto ⟨(f.val x, f.val y), edge⟩
  have xeq : d.fst = x := f.prop (congrArg (fun d => d.toProd.1) eq)
  have yeq : d.snd = y := f.prop (congrArg (fun d => d.toProd.2) eq)
  exact xeq ▸ yeq ▸ d.adj

private noncomputable def selfEquiv [Finite V] (H : SimpleGraph V) : Inj H H ≃ (H ≃g H) :=
  ⟨fun f => mutualIso f f, fun σ => ⟨σ.toHom, σ.injective⟩,
    fun _ => Subtype.ext (RelHom.ext fun _ => rfl), fun _ => RelIso.ext fun _ => rfl⟩


private abbrev Con (F : SimpleGraph U) (H : SimpleGraph V) (A B : Finset (U × U)) :=
  {f : F →g H // (∀ z ∈ A, f z.1 = f z.2) ∧ ∀ z ∈ B, f z.1 ≠ f z.2}

-- The relation generates the equivalence closure of the prescribed equality pairs.
private abbrev Rel (A : Finset (U × U)) (x y : U) := (x, y) ∈ A
private abbrev proj (A : Finset (U × U)) := Quot.mk (Rel A)
private abbrev Safe (F : SimpleGraph U) (A : Finset (U × U)) :=
  ∀ ⦃x y⦄, F.Adj x y → proj A x ≠ proj A y
private def liftMap {A : Finset (U × U)} {F : SimpleGraph U} {T : SimpleGraph V}
    (f : Con F T A ∅) : Quot (Rel A) → V := Quot.lift f.val (fun x y h => f.prop.1 (x, y) h)
private def quotientEquiv (F : SimpleGraph U) (T : SimpleGraph V) (A : Finset (U × U))
    (ok : Safe F A) : Con F T A ∅ ≃ (F.map (proj A) →g T) := by
  let lift (f : Con F T A ∅) : F.map (proj A) →g T := ⟨liftMap f, by
    rintro _ _ ⟨_, x, y, adj, rfl, rfl⟩; exact f.val.map_adj adj⟩
  let lower (g : F.map (proj A) →g T) : Con F T A ∅ :=
    ⟨⟨g ∘ proj A, fun adj => g.map_adj (map_adj_apply' adj (ok adj))⟩,
      fun z hz => congrArg g (Quot.sound (r := Rel A) hz), by simp⟩
  exact ⟨lift, lower, fun _ => Subtype.ext (RelHom.ext fun _ => rfl),
    fun _ => RelHom.ext fun z => by induction z using Quot.ind; rfl⟩
private lemma impossible {F : SimpleGraph U} (T : SimpleGraph V) {A : Finset (U × U)}
    (bad : ¬Safe F A) : IsEmpty (Con F T A ∅) := by
  unfold Safe at bad; push Not at bad; obtain ⟨x, y, adj, eq⟩ := bad
  exact ⟨fun f => (f.val.map_adj adj).ne (congrArg (liftMap f) eq)⟩

-- Check loops before using Mathlib's simple graph map, which discards them.
private lemma equalities [Finite U] {p n : ℕ} {H : SimpleGraph V} {K : SimpleGraph W}
    (same : SameUpTo p n H K) (F : SimpleGraph U) (size : Nat.card U ≤ n) (A : Finset (U × U)) :
    Nat.card (Con F H A ∅) ≡ Nat.card (Con F K A ∅) [MOD p] := by
  classical
  by_cases ok : Safe F A
  · rw [Nat.card_congr (quotientEquiv F H A ok), Nat.card_congr (quotientEquiv F K A ok)]
    have onto : Surjective (proj A) := by intro z; induction z using Quot.ind; exact ⟨_, rfl⟩
    exact profile_at same _ ((Nat.card_le_card_of_surjective _ onto).trans size)
  · have := impossible H ok; have := impossible K ok; simp; rfl

private def splitMap [DecidableEq U] [DecidableEq V] (F : SimpleGraph U) (H : SimpleGraph V)
    (A B : Finset (U × U)) (z : U × U) : Con F H A B ≃
      Con F H (insert z A) B ⊕ Con F H A (insert z B) := by
  let split (f : Con F H A B) := if h : f.val z.1 = f.val z.2 then
    Sum.inl (⟨f.val, (forall_mem_insert ..).mpr ⟨h, f.prop.1⟩, f.prop.2⟩ :
      Con F H (insert z A) B)
    else Sum.inr
      (⟨f.val, f.prop.1, (forall_mem_insert ..).mpr ⟨h, f.prop.2⟩⟩ :
        Con F H A (insert z B))
  let join : Con F H (insert z A) B ⊕ Con F H A (insert z B) → Con F H A B
    | .inl f => ⟨f.val, fun _ m => f.prop.1 _ (mem_insert_of_mem m), f.prop.2⟩
    | .inr f => ⟨f.val, f.prop.1, fun _ m => f.prop.2 _ (mem_insert_of_mem m)⟩
  refine ⟨split, join,?_,?_⟩
  · intro f; dsimp [split]; split <;> rfl
  · rintro (f | f)
    · simp [split, join, f.prop.1 z (mem_insert_self ..)]
    · simp [split, join, f.prop.2 z (mem_insert_self ..)]

private lemma constrained [Finite U] [Finite V] [Finite W] {p n : ℕ}
    {H : SimpleGraph V} {K : SimpleGraph W} (same : SameUpTo p n H K) (F : SimpleGraph U)
    (size : Nat.card U ≤ n) (A B : Finset (U × U)) :
    Nat.card (Con F H A B) ≡ Nat.card (Con F K A B) [MOD p] := by
  classical
  induction B using Finset.induction_on generalizing A with
  | empty => exact equalities same F size A
  | insert z B _ ih =>
    have h := ih A; rw [Nat.card_congr (splitMap F H A B z), Nat.card_congr (splitMap F K A B z),
      Nat.card_sum, Nat.card_sum] at h
    exact (ih (insert z A)).add_left_cancel h

private def neqPairs (U : Type*) [Fintype U] [DecidableEq U] :=
  univ.filter (fun z : U × U => z.1 ≠ z.2)
private def injEquiv [Fintype U] [DecidableEq U] (F : SimpleGraph U) (T : SimpleGraph V) :
    Inj F T ≃ Con F T ∅ (neqPairs U) := by
  apply Equiv.subtypeEquivRight; intro f; simp only [neqPairs, notMem_empty, false_implies,
    implies_true, true_and, mem_filter, mem_univ, Prod.forall]
  exact ⟨fun inj _ _ ne => inj.ne ne, fun neq x y h => by_contra fun no => neq x y no h⟩
private lemma inj_from_profile [Finite U] [Finite V] [Finite W] {p n : ℕ}
    {H : SimpleGraph V} {K : SimpleGraph W} (same : SameUpTo p n H K) (F : SimpleGraph U)
    (size : Nat.card U ≤ n) : Nat.card (Inj F H) ≡ Nat.card (Inj F K) [MOD p] := by
  classical
  let _ := Fintype.ofFinite U
  rw [Nat.card_congr (injEquiv F H), Nat.card_congr (injEquiv F K)]
  exact constrained same F size _ _

/-- **Injective counts from the bounded modular profile.** Equal homomorphism counts modulo
$p$ on all tests up to $n$ imply equal injective homomorphism counts on that same range. Each
identification quotient uses at most the original number of vertices. A collapsed edge
contributes no maps into either loopless target. This counting step does not require primality.

Source: Faben–Jerrum, [proof of Lemma 3.13, pp. 8–9](https://arxiv.org/pdf/1309.4033v1#page=8); here equality/disequality splitting replaces partition induction. -/
public theorem injective_counts [Finite U] [Finite V] [Finite W] {p n : ℕ}
    {H : SimpleGraph V} {K : SimpleGraph W} (same : SameUpTo p n H K) (F : SimpleGraph U)
    (size : Nat.card U ≤ n) : Nat.card {f : F →g H // Injective f} ≡
      Nat.card {f : F →g K // Injective f} [MOD p] := inj_from_profile same F size

private lemma one [Finite V] {p : ℕ} (hp : p.Prime) {A : SimpleGraph V}
    {B : SimpleGraph W} (red : Reduced p A) (eq : Nat.card (Inj A A) ≡ Nat.card (Inj A B) [MOD p]) :
    Nonempty (Inj A B) := by
  by_contra! no; rw [Nat.card_congr (selfEquiv A)] at eq
  exact (reduced_iff hp A).mp red (Nat.modEq_zero_iff_dvd.mp (by simpa using eq))

/-- **Bounded modular Lovász theorem.** For prime $p$, two finite $p$-reduced graphs are isomorphic
if and only if their homomorphism counts agree modulo $p$ on all sources with at most the
larger target order. A mismatch is on the *incoming* profile (maps from a test into a target).

Source: Faben–Jerrum, [Lemma 3.13 and its proof, pp. 8–9](https://arxiv.org/pdf/1309.4033v1#page=8), including the order bound from the quotient argument. -/
public theorem reduced_recognition [Finite V] [Finite W] {p : ℕ} (hp : p.Prime)
    {H : SimpleGraph V} {K : SimpleGraph W} (hr : Reduced p H) (kr : Reduced p K) :
    SameUpTo p (max (Nat.card V) (Nat.card W)) H K ↔ Nonempty (H ≃g K) := by
  constructor
  · intro same
    have h := one hp hr (injective_counts same H (le_max_left ..))
    have k := one hp kr (injective_counts same K (le_max_right ..)).symm
    exact ⟨mutualIso h.some k.some⟩
  · rintro ⟨e⟩ n _ F; rw [Nat.card_congr ((Iso.refl : F ≃g F).homCongr e)]


/-- **Each prime-order reduction strictly decreases the order.** On a finite target,
an automorphism of order $p>1$ moves at least one vertex, so its fixed subgraph has
strictly fewer vertices.

Source: Faben–Jerrum, [§3, Definition 3.5 and Theorem 3.7, pp. 5–7](https://arxiv.org/pdf/1309.4033v1#page=5). -/
public theorem fixed_smaller [Finite V] {H : SimpleGraph V} {p : ℕ} (hp : p.Prime)
    (σ : H ≃g H) (ord : orderOf σ.toEquiv = p) : Nat.card {x : V // σ x = x} < Nat.card V := by
  classical
  let _ := Fintype.ofFinite V
  simp only [Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro all
  have id' : σ.toEquiv = 1 := Equiv.ext fun v => by
    obtain ⟨x, rfl⟩ := all v; exact x.prop
  rw [id', orderOf_one] at ord; exact hp.ne_one ord.symm

/-- **Finite chain of prime-order fixed-vertex reductions.** Each counted step chooses any
automorphism of the indicated order and takes its actual fixed induced graph. At the end a
graph isomorphism permits relabeling, including between vertex types in different universes.

Source: Faben–Jerrum, [Definition 3.5, p. 5](https://arxiv.org/pdf/1309.4033v1#page=5). -/
public inductive Steps (p : ℕ) : ℕ → {A : Type u} → {B : Type v} →
    SimpleGraph A → SimpleGraph B → Prop where
  /-- **Zero-step reduction.** A relabeling of the same graph takes no fixed-point steps.

Source: Faben–Jerrum, [Definition 3.5, p. 5](https://arxiv.org/pdf/1309.4033v1#page=5). -/
  | done {A B} {H : SimpleGraph A} {K : SimpleGraph B} (iso : H ≃g K) : Steps p 0 H K
  /-- **Successor reduction.** Take one fixed-vertex reduction, then continue from the result.

Source: Faben–Jerrum, [Definition 3.5, p. 5](https://arxiv.org/pdf/1309.4033v1#page=5). -/
  | step {A B n} {H : SimpleGraph A} {K : SimpleGraph B} (σ : H ≃g H)
      (ord : orderOf σ.toEquiv = p) (tail : Steps p n (fixedGraph σ) K) : Steps p (n + 1) H K

/-- **Length bound for every reduction chain.** For a finite starting graph and a prime $p$,
the number of steps plus the final order is at most the initial order, for any sequence of
reductions by automorphisms of order $p$.

Source: Faben–Jerrum, [§3, Definition 3.5 and Theorem 3.7, pp. 5–7](https://arxiv.org/pdf/1309.4033v1#page=5); this bound quantifies termination. -/
public theorem steps_bound [Finite V] {p n : ℕ} (hp : p.Prime) {H : SimpleGraph V}
    {K : SimpleGraph W} (chain : Steps p n H K) : n + Nat.card W ≤ Nat.card V := by
  revert ‹Finite V›; induction chain with
  | done e => intro _; simp [Nat.card_congr e.toEquiv]
  | step σ ord _ ih =>
    intro _; have lt := fixed_smaller hp σ ord; have le := @ih (by infer_instance); omega

/-- **Modular invariance along a reduction chain.** For prime $p$ and a finite target, each
finite source gives the same incoming count modulo $p$ before and after a chain of reductions.

Source: Faben–Jerrum, [Theorems 3.4 and 3.7, pp. 5–9](https://arxiv.org/pdf/1309.4033v1#page=5). -/
public theorem steps_count [Finite U] [Finite V] {p n : ℕ} (hp : p.Prime) (F : SimpleGraph U)
    {H : SimpleGraph V} {K : SimpleGraph W} (chain : Steps p n H K) :
    Nat.card (F →g H) ≡ Nat.card (F →g K) [MOD p] := by
  revert ‹Finite V›; induction chain with
  | done e => intro _; rw [Nat.card_congr ((Iso.refl : F ≃g F).homCongr e)]
  | step σ ord _ ih => intro _; exact (step_count hp F σ ord).trans (@ih (by infer_instance))

private lemma transfer [Finite V] [Finite W] {p : ℕ} (hp : p.Prime) {H : SimpleGraph V}
    {K : SimpleGraph W} (e : H ≃g K) : Reduced p H ↔ Reduced p K := by
  rw [reduced_iff hp H, reduced_iff hp K, Nat.card_congr (e.relIsoCongr e)]

/-- **Existence of a terminal reduced form.** For prime $p$, every finite simple graph admits
a chain ending in a reduced graph on $k$ labeled vertices for some $k$. Neither this
labeling nor the choices producing it are claimed to be unique.

Source: Faben–Jerrum, [Theorem 3.7, p. 7 and proof p. 9](https://arxiv.org/pdf/1309.4033v1#page=7). -/
public theorem terminal_exists {p : ℕ} (hp : p.Prime) {A : Type u} [Finite A] (H : SimpleGraph A) :
    ∃ n k, ∃ K : SimpleGraph (Fin k), Steps p n H K ∧ Reduced p K := by
  classical
  by_cases red : Reduced p H
  · let _ := Fintype.ofFinite A
    let e := H.overFinIso (n := Nat.card A) Nat.card_eq_fintype_card.symm
    exact ⟨0, _, _,.done e,(transfer hp e).mp red⟩
  · unfold Reduced at red; push Not at red; obtain ⟨σ, ord⟩ := red
    obtain ⟨n, k, K, chain, redK⟩ := terminal_exists hp (A := {x : A // σ x = x}) (fixedGraph σ)
    exact ⟨n + 1, k, K,.step σ ord chain, redK⟩
termination_by Nat.card A
decreasing_by exact fixed_smaller hp σ ord

/-- **Canonical prime reduction and modular indistinguishability.** For prime $p$, finite
targets and any terminal reductions of them, equality of the original bounded modular
profiles is equivalent to isomorphism of the two terminal graphs. Thus the counts determine
the terminal isomorphism class, not necessarily the isomorphism class of the original target.

Source: Faben–Jerrum, [Theorems 3.4, 3.7 and Lemma 3.13, pp. 5–9](https://arxiv.org/pdf/1309.4033v1#page=7). -/
public theorem canonical_iff [Finite V] [Finite W] {A B : Type*} [Finite A] [Finite B]
    {p s t : ℕ} (hp : p.Prime) {H : SimpleGraph V} {K : SimpleGraph W}
    {J : SimpleGraph A} {L : SimpleGraph B} (left : Steps p s H J) (right : Steps p t K L)
    (jr : Reduced p J) (lr : Reduced p L) :
    SameUpTo p (max (Nat.card V) (Nat.card W)) H K ↔ Nonempty (J ≃g L) := by
  constructor
  · intro eq; apply (reduced_recognition hp jr lr).mp; intro k bound F
    have l := steps_bound hp left; have r := steps_bound hp right
    exact (steps_count hp F left).symm.trans ((eq _ (by omega) F).trans (steps_count hp F right))
  · rintro ⟨iso⟩ k _ F; apply (steps_count hp F left).trans
    rw [Nat.card_congr ((Iso.refl : F ≃g F).homCongr iso)]; exact (steps_count hp F right).symm

/-- **Uniqueness up to isomorphism for all terminal chains.** For a prime $p$, two reductions of the
same finite graph can have different lengths or fixed sets. If both endpoints are $p$-reduced,
they are isomorphic.

Source: Faben–Jerrum, [Theorem 3.7, pp. 7, 9](https://arxiv.org/pdf/1309.4033v1#page=7). -/
public theorem terminal_unique [Finite V] [Finite W] {B : Type*} [Finite B] {p m n : ℕ}
    (hp : p.Prime) {H : SimpleGraph V} {K : SimpleGraph W} {L : SimpleGraph B}
    (a : Steps p m H K) (b : Steps p n H L) (hr : Reduced p K) (lr : Reduced p L) :
    Nonempty (K ≃g L) := (canonical_iff hp a b hr lr).mp fun _ _ _ => Nat.ModEq.rfl


/-- **Small distinguishing graph for inequivalent terminal forms.** For prime $p$, if two finite
targets reduce to nonisomorphic reduced forms, some source on at most the larger original
order gives different residues. Conversely, an isomorphism of terminal forms hides no larger
witness: every finite source then gives congruent counts.

Source: Faben–Jerrum, [Lemma 3.13 and proof of Theorem 3.7, pp. 8–9](https://arxiv.org/pdf/1309.4033v1#page=9). -/
public theorem distinguishing_test [Finite V] [Finite W] {A B : Type*} [Finite A] [Finite B]
    {p s t : ℕ} (hp : p.Prime) {H : SimpleGraph V} {K : SimpleGraph W}
    {J : SimpleGraph A} {L : SimpleGraph B} (left : Steps p s H J) (right : Steps p t K L)
    (jr : Reduced p J) (lr : Reduced p L) :
    (¬Nonempty (J ≃g L)) ↔ ∃ k ≤ max (Nat.card V) (Nat.card W), ∃ F : SimpleGraph (Fin k),
      ¬Nat.card (F →g H) ≡ Nat.card (F →g K) [MOD p] := by
  rw [← canonical_iff hp left right jr lr, SameUpTo]; push Not; rfl

/-- **Bounded profiles suffice for every finite source.** For a prime modulus $p$, agreement on
sources up to the larger target order implies agreement on every finite simple source. The
targets need not be reduced.

Source: Faben–Jerrum, [Theorem 3.4, Lemma 3.13 and Theorem 3.7, pp. 5–9](https://arxiv.org/pdf/1309.4033v1#page=8). -/
public theorem all_tests [Finite U] [Finite V] [Finite W] {p : ℕ} (hp : p.Prime)
    {H : SimpleGraph V} {K : SimpleGraph W} (same : SameUpTo p (max (Nat.card V) (Nat.card W)) H K)
    (F : SimpleGraph U) : Nat.card (F →g H) ≡ Nat.card (F →g K) [MOD p] := by
  obtain ⟨_, _, _, a, jr⟩ := terminal_exists hp H; obtain ⟨_, _, _, b, lr⟩ := terminal_exists hp K
  obtain ⟨e⟩ := (canonical_iff hp a b jr lr).mp same
  apply (steps_count hp F a).trans; rw [Nat.card_congr ((Iso.refl : F ≃g F).homCongr e)]
  exact (steps_count hp F b).symm

/-- **Finite graph-homomorphism evaluator.** Count the vertex maps that preserve every
edge. Compute an ordinary natural number; reducing the result modulo $p$ evaluates a
coordinate of the modular Lovász profile.

Source: Faben–Jerrum, [Definition 3.9, p. 7](https://arxiv.org/pdf/1309.4033v1#page=7). -/
@[expose] public def count [Fintype U] [Fintype V] [DecidableEq U] (F : SimpleGraph U)
    (H : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel H.Adj] : ℕ :=
  (univ.filter fun f : U → V => ∀ x y, F.Adj x y → H.Adj (f x) (f y)).card

/-- **Correctness of finite count evaluation.** The number of accepted vertex tables
equals the number of graph homomorphisms from the source to the target.

Source: Faben–Jerrum, [Definition 3.9, p. 7](https://arxiv.org/pdf/1309.4033v1#page=7); the evaluator realizes its coordinates. -/
public theorem count_spec [Fintype U] [Fintype V] [DecidableEq U] (F : SimpleGraph U)
    (H : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel H.Adj] :
    count F H = Nat.card (F →g H) := by
  let S := univ.filter fun f : U → V => ∀ x y, F.Adj x y → H.Adj (f x) (f y)
  let e : S ≃ (F →g H) :=
    ⟨fun f => ⟨f.val, fun {x y} adj => (mem_filter.mp f.prop).2 x y adj⟩,
      fun f => ⟨f, mem_filter.mpr ⟨mem_univ _, fun _ _ adj => f.map_adj adj⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]; rfl

/-- **Checking a prime-order automorphism table.** Verify adjacency preservation, that some
vertex moves, and that iterating the table $p$ times fixes every vertex. For prime $p$, these
conditions guarantee exactly order $p$, not just an order dividing $p$.

Source: Faben–Jerrum, [§3, Definition 3.5, p. 5](https://arxiv.org/pdf/1309.4033v1#page=5), for admissible reduction witnesses. -/
@[expose] public def checkStep [Fintype V] [DecidableEq V] (p : ℕ) (H : SimpleGraph V)
    [DecidableRel H.Adj] (f : V → V) : Bool := decide ((∀ x y, H.Adj x y → H.Adj (f x) (f y)) ∧
      (∃ x, f x ≠ x) ∧ ∀ x, f^[p] x = x)

/-- **Correctness of the reduction witness checker.** Acceptance is equivalent to being
the vertex map of an actual graph automorphism of the specified prime order.

Source: Faben–Jerrum, [§3, Definition 3.5, p. 5](https://arxiv.org/pdf/1309.4033v1#page=5); the finite verification is derived here. -/
public theorem checkStep_spec [Fintype V] [DecidableEq V] {p : ℕ} (hp : p.Prime)
    (H : SimpleGraph V) [DecidableRel H.Adj] (f : V → V) : checkStep p H f = true ↔
      ∃ σ : H ≃g H, orderOf σ.toEquiv = p ∧ ∀ x, σ x = f x := by
  rw [checkStep, decide_eq_true_eq]
  constructor
  · rintro ⟨hom, ⟨x, moved⟩, per⟩
    have inj : Injective f := by
      intro y z eq; have e := congrArg f^[p - 1] eq
      rw [← iterate_succ_apply, ← iterate_succ_apply,
        show (p - 1).succ = p by have := hp.pos; omega,
        per, per] at e; exact e
    let h : Inj H H := ⟨⟨f, fun {_ _} e => hom _ _ e⟩, inj⟩
    let σ := mutualIso h h
    let _ : Fact p.Prime := ⟨hp⟩
    refine ⟨σ, orderOf_eq_prime ?_ ?_, fun _ => rfl⟩
    · apply Equiv.ext; intro v; change (σ.toEquiv ^ p) v = v; rw [Equiv.Perm.coe_pow]; exact per v
    · intro same; exact moved (congrArg (fun g : Equiv.Perm V => g x) same)
  · rintro ⟨σ, ord, eq⟩; have fs : f = σ.toEquiv := funext fun x => (eq x).symm; subst f
    refine ⟨fun _ _ e => σ.toHom.map_adj e,?_,?_⟩
    · by_contra! fixed; have id' : σ.toEquiv = 1 := Equiv.ext fixed
      rw [id', orderOf_one] at ord; exact hp.ne_one ord.symm
    · intro x; rw [← Equiv.Perm.coe_pow, ← ord, pow_orderOf_eq_one]; rfl

/-- **Finite reducedness test.** Reject when a nonidentity edge-preserving vertex map has
$p$th iterate equal to the identity. For prime $p$ this detects an automorphism of exact order
$p$; for composite $p$ the order of such a map can be a proper divisor.

Source: Faben–Jerrum, [Definition 3.5 and Lemma 3.12, pp. 5–7](https://arxiv.org/pdf/1309.4033v1#page=5). -/
@[expose] public def terminal [Fintype V] [DecidableEq V] (p : ℕ) (H : SimpleGraph V)
    [DecidableRel H.Adj] : Bool := decide (∀ f : V → V, checkStep p H f = false)

/-- **Correctness of the terminal test.** For prime $p$, the finite check accepts exactly
the graphs with no automorphism of order $p$. This includes the empty graph.

Source: Faben–Jerrum, [Definition 3.5, p. 5](https://arxiv.org/pdf/1309.4033v1#page=5), for terminality. -/
public theorem terminal_spec [Fintype V] [DecidableEq V] {p : ℕ} (hp : p.Prime) (H : SimpleGraph V)
    [DecidableRel H.Adj] : terminal p H = true ↔ Reduced p H := by
  simp only [terminal, decide_eq_true_eq, ← Bool.not_eq_true, checkStep_spec hp, Reduced]
  constructor
  · intro all σ ord; exact all (fun x => σ x) ⟨σ, ord, fun _ => rfl⟩
  · rintro red f ⟨σ, ord, _⟩; exact red σ ord


/-- **A checked table gives a genuine one-step reduction.** Use the induced graph on the
fixed vertices of the supplied table itself, without having to compute an inverse table or
choose labels for the survivors.

Source: Faben–Jerrum, [Definition 3.5, p. 5](https://arxiv.org/pdf/1309.4033v1#page=5); this connects the finite certificate to the mathematical reduction relation. -/
public theorem checked_step [Fintype V] [DecidableEq V] {p : ℕ} (hp : p.Prime) (H : SimpleGraph V)
    [DecidableRel H.Adj] (f : V → V) (pass : checkStep p H f = true) :
    Steps p 1 H (H.induce {x | f x = x}) := by
  obtain ⟨σ, ord, eq⟩ := (checkStep_spec hp H f).mp pass
  have he : (fun v => σ v) = f := funext eq; subst f
  exact .step σ ord (.done .refl)

/-- **Simple graph presented by a Boolean test table.** Symmetrize the table and omit diagonal
entries, so every finite labeled simple source has a presentation.

Source: Faben–Jerrum, [Definition 3.9, p. 7](https://arxiv.org/pdf/1309.4033v1#page=7), for the incoming test graphs; this finite coding is derived here. -/
public abbrev probe {k : ℕ} (b : Fin k → Fin k → Bool) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel (fun x y => b x y)
/-- **Decidable adjacency of a binary probe.** Evaluate its symmetrized loopless adjacency.

Source: Faben–Jerrum, [Definition 3.9, p. 7](https://arxiv.org/pdf/1309.4033v1#page=7), for the source tests. -/
public instance instDecidableProbe {k : ℕ} (b : Fin k → Fin k → Bool) :
    DecidableRel (probe b).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (b x y = true ∨ b y x = true)))

/-- **Exhaustive comparison of bounded modular profiles.** Enumerate binary adjacency tables
on each source order from zero through $n$, symmetrizing and removing loops before counting.
Redundant tables do not change an all-tests decision. This verifier is intended for small
graphs; no complexity bound is asserted.

Source: Faben–Jerrum, [Definition 3.9 and proof of Lemma 3.13, pp. 7–9](https://arxiv.org/pdf/1309.4033v1#page=8); this is a finite evaluation of the distinguishing criterion. -/
@[expose] public def compareProfiles [Fintype V] [Fintype W] (p n : ℕ) (H : SimpleGraph V)
    (K : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel K.Adj] : Bool := decide
  (∀ k : Fin (n + 1), ∀ b : Fin k.val → Fin k.val → Bool,
    count (probe b) H % p = count (probe b) K % p)

/-- **Soundness and completeness of bounded profile comparison.** The exhaustive Boolean
test agrees with the profile over *all* simple graphs up to the bound, not just isomorphism
representatives or a particular set of trees or connected sources.

Source: Faben–Jerrum, [Lemma 3.13, pp. 8–9](https://arxiv.org/pdf/1309.4033v1#page=8); the binary representation is derived here. -/
public theorem compareProfiles_spec [Fintype V] [Fintype W] (p n : ℕ) (H : SimpleGraph V)
    (K : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel K.Adj] :
    compareProfiles p n H K = true ↔ SameUpTo p n H K := by
  rw [compareProfiles, decide_eq_true_eq]; simp only [count_spec]; constructor
  · classical
    intro cmp k le F
    let b (x y : Fin k) := decide (F.Adj x y)
    have eq : probe b = F := by
      ext x y; change (x ≠ y ∧ (b x y = true ∨ b y x = true)) ↔ F.Adj x y
      simp only [b, decide_eq_true_eq, F.adj_comm y x, or_self]
      exact ⟨And.right, fun e => ⟨e.ne, e⟩⟩
    exact eq ▸ cmp ⟨k, by omega⟩ b
  · intro same k b; exact same k.val (by have := k.isLt; omega) (probe b)


/-- **First admissible reduction table.** Enumerate vertex functions in a fixed vertex order
and take the first one passing the prime-order certificate. The order only selects a witness;
it is not used in modular recognition.

Source: Faben–Jerrum, [Definition 3.5, p. 5](https://arxiv.org/pdf/1309.4033v1#page=5); this finite choice of a step is derived here. -/
@[expose] public def findStep [Fintype V] [LinearOrder V] (p : ℕ) (H : SimpleGraph V)
    [DecidableRel H.Adj] : Option (V → V) :=
  let vals := (univ : Finset V).sort (· ≤ ·)
  let fs := vals.foldr (fun x acc =>
    vals.flatMap fun y => acc.map fun f z => if z = x then y else f z) [id]
  fs.find? (checkStep p H)

private lemma found [Fintype V] [LinearOrder V] {p : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj]
    {f : V → V} (eq : findStep p H = some f) : checkStep p H f = true := List.find?_some eq

private lemma none_reduced [Fintype V] [LinearOrder V] {p : ℕ} (hp : p.Prime) (H : SimpleGraph V)
    [DecidableRel H.Adj] (eq : findStep p H = none) : Reduced p H := by
  let vals := (univ : Finset V).sort (· ≤ ·)
  let tables (l : List V) :=
    l.foldr (fun x acc => vals.flatMap fun y => acc.map fun f z => if z = x then y else f z) [id]
  have covers (l : List V) (f : V → V) : ∃ g ∈ tables l, ∀ x ∈ l, g x = f x := by
    induction l with
    | nil => exact ⟨id, by simp [tables], by simp⟩
    | cons x l ih =>
      obtain ⟨g, m, agree⟩ := ih
      refine ⟨(fun z => if z = x then f x else g z), List.mem_flatMap.mpr ⟨f x, by simp [vals],
        List.mem_map.mpr ⟨g, m, rfl⟩⟩, ?_⟩
      intro y hy; by_cases e : y = x
      · simp [e]
      · simpa [e] using agree y ((List.mem_cons.mp hy).resolve_left e)
  intro σ ord; obtain ⟨g, m, agree⟩ := covers vals (fun x => σ x)
  have ident : ∀ x, σ x = g x := fun x => (agree x (by simp [vals])).symm
  exact List.find?_eq_none.mp eq g m ((checkStep_spec hp H g).mpr ⟨σ, ord, ident⟩)

/-- **Bounded fixed-point reduction on ordered vertices.** With a given step budget, take the
first admissible table and recurse on its fixed induced graph. Return surviving original
vertex labels. With too little budget the result need not be terminal.

Source: Faben–Jerrum, [Definition 3.5 and Theorem 3.7, pp. 5–9](https://arxiv.org/pdf/1309.4033v1#page=5); this reducer enumerates vertex tables rather than assuming an automorphism oracle. -/
@[expose] public def survivors (p : ℕ) : (budget : ℕ) → {A : Type u} → [Fintype A] →
    [LinearOrder A] → (H : SimpleGraph A) → [DecidableRel H.Adj] → Finset A
  | 0, _, _, _, _, _ => univ
  | k + 1, _, _, _, H, _ => match findStep p H with
    | none => univ
    | some f => (survivors p k (H.induce {x | f x = x})).map (Embedding.subtype _)

private lemma postIso {p n : ℕ} {H : SimpleGraph U} {J : SimpleGraph V} {K : SimpleGraph W}
    (chain : Steps p n H J) (e : J ≃g K) : Steps p n H K := by
  induction chain with
  | done i => exact .done (e.comp i)
  | step σ ord _ ih => exact .step σ ord (ih e)

private noncomputable def flatten {H : SimpleGraph V} {f : V → V} (R : Finset {x // f x = x}) :
    (H.induce {x | f x = x}).induce (R : Set _) ≃g
      H.induce ((R.map (Embedding.subtype _)) : Set V) :=
  { toEquiv := R.equivMap (Embedding.subtype _)
    map_rel_iff' := Iff.rfl }

private lemma survives [Fintype V] [LinearOrder V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {p : ℕ} (hp : p.Prime) (fuel : ℕ) (enough : Fintype.card V ≤ fuel) :
    ∃ m, Steps p m H (H.induce (survivors p fuel H : Set V)) ∧
      Reduced p (H.induce (survivors p fuel H : Set V)) := by
  induction fuel generalizing V with
  | zero =>
    have emp : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    have red : Reduced p H := fun σ ord => by
      have eq : σ.toEquiv = 1 := Subsingleton.elim ..
      rw [eq, orderOf_one] at ord; exact hp.ne_one ord.symm
    rw [survivors, coe_univ]; let e := H.induceUnivIso.symm
    exact ⟨0,.done e,(transfer hp e).mp red⟩
  | succ k ih =>
    rw [survivors]; cases h : findStep p H with
    | none => rw [coe_univ]; let e := H.induceUnivIso.symm
              exact ⟨0,.done e,(transfer hp e).mp (none_reduced hp H h)⟩
    | some f =>
      obtain ⟨σ, ord, eq⟩ := (checkStep_spec hp H f).mp (found h)
      have he : (fun x => σ x) = f := funext eq; subst f
      have lt := fixed_smaller hp σ ord; simp only [Nat.card_eq_fintype_card] at lt
      let T := H.induce {x | σ x = x}
      obtain ⟨m, tail, red⟩ := ih (V := {x // σ x = x}) T (by omega)
      let e := flatten (H := H) (f := fun v => σ v) (survivors p k T)
      exact ⟨m + 1,.step σ ord (postIso tail e),(transfer hp e).mp red⟩

/-- **Correctness of the executable normalizer.** For prime $p$, a budget of the original vertex
count suffices: the graph induced by the returned labels is reached by fixed-point steps of
order $p$ and has no remaining automorphism of that order.

Source: Faben–Jerrum, [Theorem 3.7, pp. 7, 9](https://arxiv.org/pdf/1309.4033v1#page=7), for the terminal isomorphism class; the budget and implementation are verified here. -/
public theorem survivors_spec [Fintype V] [LinearOrder V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {p : ℕ} (hp : p.Prime) :
    ∃ n, Steps p n H (H.induce (survivors p (Fintype.card V) H : Set V)) ∧
      Reduced p (H.induce (survivors p (Fintype.card V) H : Set V)) := survives H hp _ le_rfl

end SimpleGraph.ModularHom
