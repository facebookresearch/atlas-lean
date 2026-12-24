/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.CallByNeed.NaturalSemantics
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# Launchbury's original natural semantics

The arithmetic-free fragment reuses `CallByNeed.Expr`, `Binds`, and `Heap`.
Finite rule trees retain the original variable-rule renaming. Fresh names are
checked across the whole tree, including both premises of an application.
-/

namespace Cslib.Languages.LambdaCalculus.CallByNeed.Launchbury

universe u

@[expose] public section

mutual

/-- The unnormalized language, allowing arbitrary application arguments. -/
inductive Raw (V : Type u) where
  | var : V → Raw V
  | lam : V → Raw V → Raw V
  | app : Raw V → Raw V → Raw V
  | letrec : RawBinds V → Raw V → Raw V

/-- A finite group of mutually recursive bindings. -/
inductive RawBinds (V : Type u) where
  | nil : RawBinds V
  | cons : V → Raw V → RawBinds V → RawBinds V

end

/-- The names bound by one raw recursive binding group. -/
def RawBinds.vars {V : Type u} : RawBinds V → List V
  | .nil => []
  | .cons x _ bs => x :: bs.vars

mutual

/-- All names occurring in a raw term. -/
def Raw.names {V : Type u} [DecidableEq V] : Raw V → Finset V
  | .var x => {x}
  | .lam x e => insert x e.names
  | .app e a => e.names ∪ a.names
  | .letrec bs e => bs.names ∪ e.names

/-- All names occurring in raw bindings. -/
def RawBinds.names {V : Type u} [DecidableEq V] : RawBinds V → Finset V
  | .nil => ∅
  | .cons x e bs => insert x (e.names ∪ bs.names)

end

mutual

/-- Recursive binding groups have distinct keys; shadowing between scopes is allowed. -/
def Raw.WellFormed {V : Type u} : Raw V → Prop
  | .var _ => True
  | .lam _ e => e.WellFormed
  | .app e a => e.WellFormed ∧ a.WellFormed
  | .letrec bs e => bs.vars.Nodup ∧ bs.WellFormed ∧ e.WellFormed

/-- Every right-hand side is a well-formed raw term. -/
def RawBinds.WellFormed {V : Type u} : RawBinds V → Prop
  | .nil => True
  | .cons _ e bs => e.WellFormed ∧ bs.WellFormed

end

mutual

/-- Membership in the original language, excluding numerals and addition. -/
def Pure {V : Type u} : Expr V → Prop
  | .var _ => True
  | .lam _ e => Pure e
  | .app e _ => Pure e
  | .letrec bs e => PureBinds bs ∧ Pure e
  | .num _ => False
  | .add _ _ => False

/-- The original language's recursive bindings. -/
def PureBinds {V : Type u} : Binds V → Prop
  | .nil => True
  | .cons _ e bs => Pure e ∧ PureBinds bs

end

mutual

/-- Binder occurrences, retaining multiplicities to express global distinctness. -/
def binders {V : Type u} : Expr V → List V
  | .var _ => []
  | .lam x e => x :: binders e
  | .app e _ => binders e
  | .letrec bs e => bindingBinders bs ++ binders e
  | .num _ => []
  | .add e a => binders e ++ binders a

/-- All binding occurrences in a recursive group, including its right-hand sides. -/
def bindingBinders {V : Type u} : Binds V → List V
  | .nil => []
  | .cons x e bs => x :: (binders e ++ bindingBinders bs)

end

/-- Pure (no numerals or addition) variable-argument syntax whose binders are pairwise distinct and
distinct from its free names. -/
def Normalized {V : Type u} [DecidableEq V] (e : Expr V) : Prop :=
  Pure e ∧ (binders e).Nodup ∧ Disjoint (binders e).toFinset e.fv

/-- Extend a renaming simultaneously; the same environment scopes over every recursive RHS. -/
def extend {V : Type u} [DecidableEq V] (ρ : V → V) (σ : List (V × V)) (x : V) : V :=
  (σ.lookup x).getD (ρ x)

mutual

/-- The normalizing transformation, with an environment for the renamed binders. -/
inductive Normalizes {V : Type u} [DecidableEq V] : (V → V) → Raw V → Expr V → Prop
  | var (ρ : V → V) (x : V) : Normalizes ρ (.var x) (.var (ρ x))
  | lam {ρ : V → V} {x y : V} {a : Raw V} {e : Expr V} :
      Normalizes (extend ρ [(x, y)]) a e → Normalizes ρ (.lam x a) (.lam y e)
  | appVar {ρ : V → V} {a : Raw V} {e : Expr V} {x : V} :
      Normalizes ρ a e → Normalizes ρ (.app a (.var x)) (.app e (ρ x))
  | appLet {ρ : V → V} {a b : Raw V} {e d : Expr V} {y : V} :
      (∀ x, b ≠ .var x) → Normalizes ρ a e → Normalizes ρ b d →
      Normalizes ρ (.app a b) (.letrec (.cons y d .nil) (.app e y))
  | letrec {ρ : V → V} {bs : RawBinds V} {a : Raw V} {ps : List V}
      {ds : Binds V} {e : Expr V} :
      NormalizesBinds (extend ρ (bs.vars.zip ps)) bs ps ds →
      Normalizes (extend ρ (bs.vars.zip ps)) a e →
      Normalizes ρ (.letrec bs a) (.letrec ds e)

/-- Normalize all recursive right-hand sides using the already extended environment. -/
inductive NormalizesBinds {V : Type u} [DecidableEq V] :
    (V → V) → RawBinds V → List V → Binds V → Prop
  | nil (ρ : V → V) : NormalizesBinds ρ .nil [] .nil
  | cons {ρ : V → V} {x y : V} {a : Raw V} {bs : RawBinds V}
      {ps : List V} {e : Expr V} {ds : Binds V} :
      Normalizes ρ a e → NormalizesBinds ρ bs ps ds →
      NormalizesBinds ρ (.cons x a bs) (y :: ps) (.cons y e ds)

end

/-- A heap with no duplicate binding names (so it represents a finite partial function), all of
whose bound expressions are pure (no numerals or addition). -/
def ValidHeap {V : Type u} (Γ : Heap V) : Prop :=
  (List.map Prod.fst Γ).Nodup ∧ ∀ b ∈ Γ, Pure b.2

/-- All term binders in a heap. Heap keys are separate binding occurrences. -/
def heapBinders {V : Type u} (Γ : Heap V) : List V := Γ.flatMap fun b => binders b.2

/-- A pure heap and term (no numerals or addition) obeying the global naming convention: heap keys,
heap binders and term binders are pairwise distinct, and no binder is a free name of the heap or the
term (so no capture). -/
def Good {V : Type u} [DecidableEq V] (Γ : Heap V) (e : Expr V) : Prop :=
  ValidHeap Γ ∧ Pure e ∧
    (List.map Prod.fst Γ ++ heapBinders Γ ++ binders e).Nodup ∧
    Disjoint (heapBinders Γ ++ binders e).toFinset (Γ.fv ∪ e.fv)

/-- Weak head normal forms are exactly abstractions; their bodies are not evaluated. -/
def WHNF {V : Type u} (z : Expr V) : Prop := ∃ x e, z = .lam x e

/-- Finite derivation trees built from Launchbury's four rules (abstraction, application,
variable, let). In the variable rule, the value $z$ cached in the heap and the returned copy,
$z$ with its names permuted by a permutation $\pi$ fixing the free names of $z$, may differ. -/
inductive Derivation {V : Type u} [DecidableEq V] :
    Heap V → Expr V → Heap V → Expr V → Type u
  | lam {Γ : Heap V} {x : V} {e : Expr V} :
      Derivation Γ (.lam x e) Γ (.lam x e)
  | app {Γ Δ Θ : Heap V} {e e' z : Expr V} {x y : V} :
      Derivation Γ e Δ (.lam y e') →
      Derivation Δ (e'.subst [(y, x)]) Θ z → Derivation Γ (.app e x) Θ z
  | var {Γ Δ : Heap V} {x : V} {e z : Expr V} (π : Equiv.Perm V) :
      (∀ y ∈ z.fv, π y = y) → Γ.lookup x = some e → x ∉ Δ.dom →
      Derivation (Γ.erase x) e Δ z →
      Derivation Γ (.var x) ((x, z) :: Δ) (z.map π)
  | letrec {Γ Δ : Heap V} {bs : Binds V} {e z : Expr V} :
      Derivation (bs.vars.zip bs.exprs ++ Γ) e Δ z →
      Derivation Γ (.letrec bs e) Δ z

/-- The names newly allocated by variable-rule renamings, across the whole tree. -/
def Derivation.newNames {V : Type u} [DecidableEq V] {Γ Δ : Heap V} {e z : Expr V} :
    Derivation Γ e Δ z → List V
  | .lam => []
  | .app d₁ d₂ => d₁.newNames ++ d₂.newNames
  | .var (z := w) π _ _ _ d => d.newNames ++ (binders w).map π
  | .letrec d => d.newNames

/-- Every judgment in the tree respects the syntax, heap, and naming invariants. -/
def Derivation.valid {V : Type u} [DecidableEq V] {Γ Δ : Heap V} {e z : Expr V}
    (d : Derivation Γ e Δ z) : Prop :=
  Good Γ e ∧ Good Δ z ∧ match d with
    | .lam => True
    | .app d₁ d₂ => d₁.valid ∧ d₂.valid
    | .var _ _ _ _ d => d.valid
    | .letrec d => d.valid

/-- Freshness for the entire derivation, rather than just the variable rule's local heap. -/
def Derivation.fresh {V : Type u} [DecidableEq V] {Γ Δ : Heap V} {e z : Expr V}
    (d : Derivation Γ e Δ z) : Prop :=
  d.newNames.Nodup ∧ Disjoint d.newNames.toFinset (Γ.names ∪ e.names)

/-- Equality of the partial functions represented by two heaps, ignoring list order. -/
def SameHeap {V : Type u} [DecidableEq V] (Γ Δ : Heap V) : Prop :=
  ∀ x, Γ.lookup x = Δ.lookup x

/-- Missing normalization and original natural-semantics data, with their exact specifications. -/
structure NaturalSemantics (V : Type u) [DecidableEq V] where
  normalize : (A : Finset V) → (a : Raw V) → a.WellFormed →
    {e : Expr V // Normalizes id a e ∧ Normalized e ∧
      Disjoint (binders e).toFinset (A ∪ a.names)}
  evaluate : Heap V → Expr V → Heap V → Expr V → Prop
  evaluate_iff : ∀ Γ e Δ z, evaluate Γ e Δ z ↔
    Good Γ e ∧ Good Δ z ∧ ∃ Γ' Δ', SameHeap Γ Γ' ∧ SameHeap Δ Δ' ∧
      ∃ d : Derivation Γ' e Δ' z, d.valid ∧ d.fresh
  result_whnf : ∀ Γ e Δ z, evaluate Γ e Δ z → WHNF z
  black_hole : ∀ Γ x Δ z, Γ.lookup x = none → ¬ evaluate Γ (.var x) Δ z

end

section

variable {V : Type u} [DecidableEq V]

private def FreshFor (xs : List V) (A : Finset V) : Prop :=
  xs.Nodup ∧ Disjoint xs.toFinset A

private theorem FreshFor.mono {xs : List V} {A B : Finset V} (h : FreshFor xs B)
    (hAB : A ⊆ B) : FreshFor xs A :=
  ⟨h.1, h.2.mono_right hAB⟩

private theorem FreshFor.notMem {xs : List V} {A : Finset V} (h : FreshFor xs A)
    {x : V} (hx : x ∈ A) : x ∉ xs :=
  fun hm => Finset.disjoint_left.mp h.2 (List.mem_toFinset.mpr hm) hx

private theorem FreshFor.cons {xs : List V} {A : Finset V} {x : V} (h : FreshFor xs A)
    (hx : x ∉ A) (hxs : x ∉ xs) : FreshFor (x :: xs) A :=
  ⟨List.nodup_cons.mpr ⟨hxs, h.1⟩, by simpa [Finset.disjoint_insert_left, hx] using h.2⟩

private theorem FreshFor.append {xs ys : List V} {A : Finset V} (hx : FreshFor xs A)
    (hy : FreshFor ys (A ∪ xs.toFinset)) : FreshFor (xs ++ ys) A := by
  have ⟨hyA, hyx⟩ := Finset.disjoint_union_right.mp hy.2
  refine ⟨List.nodup_append'.mpr ⟨hx.1, hy.1, ?_⟩, ?_⟩
  · intro z hz hm
    exact Finset.disjoint_left.mp hyx (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hz)
  · rw [List.toFinset_append, Finset.disjoint_union_left]
    exact ⟨hx.2, hyA⟩

private theorem exists_fresh_list [Infinite V] (A : Finset V) (n : ℕ) :
    ∃ ps : List V, ps.length = n ∧ FreshFor ps A := by
  obtain ⟨s, hs, hcard⟩ := A.finite_toSet.infinite_compl.exists_subset_card_eq n
  refine ⟨s.toList, by simpa using hcard, s.nodup_toList, ?_⟩
  rw [Finset.toList_toFinset]
  exact Finset.disjoint_left.mpr fun _ hx => hs hx

private theorem extend_mem {ρ : V → V} {σ : List (V × V)} {F : Finset V} {x : V}
    (hx : ρ x ∈ F) : extend ρ σ x ∈ F ∪ (σ.map Prod.snd).toFinset := by
  unfold extend
  cases h : σ.lookup x with
  | none => exact Finset.mem_union_left _ hx
  | some y =>
    obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp h
    exact Finset.mem_union_right _ (by simp)

-- `F` bounds the free names after renaming. `A` is the larger set forbidden to binders.
private def TermNormalizable (a : Raw V) : Prop :=
  ∀ (ρ : V → V) (F A : Finset V), F ⊆ A → (∀ x ∈ a.names, ρ x ∈ F) → a.WellFormed →
    ∃ e, Normalizes ρ a e ∧ Pure e ∧ FreshFor (binders e) A ∧ e.fv ⊆ F

-- The group's new keys are already in scope in every RHS, but are themselves binders of the group.
private def BindingsNormalizable (bs : RawBinds V) : Prop :=
  ∀ (ρ : V → V) (F A : Finset V) (ps : List V), ps.length = bs.vars.length →
    FreshFor ps A → ps.toFinset ⊆ F → (∀ x ∈ bs.names, ρ x ∈ F) → bs.WellFormed →
    ∃ ds, NormalizesBinds ρ bs ps ds ∧ PureBinds ds ∧ ds.vars = ps ∧
      FreshFor (bindingBinders ds) A ∧ ds.fv ⊆ F

private theorem normalize_term [Infinite V] (a : Raw V) : TermNormalizable a := by
  refine Raw.rec (motive_1 := TermNormalizable) (motive_2 := BindingsNormalizable)
    ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro x ρ F A _ hρ _
    refine ⟨.var (ρ x), .var ρ x, trivial, ?_, ?_⟩
    · simp [binders, FreshFor]
    · simpa [Expr.fv] using hρ x (by simp [Raw.names])
  · intro x a ih ρ F A hFA hρ hw
    obtain ⟨y, hy⟩ := A.exists_notMem
    have hρ' : ∀ z ∈ a.names, extend ρ [(x, y)] z ∈ insert y F := by
      intro z hz
      simpa [Finset.union_comm] using extend_mem (σ := [(x, y)]) (hρ z (by simp [Raw.names, hz]))
    obtain ⟨e, he, hp, hb, hf⟩ := ih _ _ _ (Finset.insert_subset_insert y hFA) hρ' hw
    refine ⟨.lam y e, .lam he, hp, ?_, ?_⟩
    · exact (hb.mono (Finset.subset_insert _ _)).cons hy (hb.notMem (Finset.mem_insert_self _ _))
    · intro z hz
      obtain ⟨hzy, hze⟩ := Finset.mem_erase.mp hz
      exact (Finset.mem_insert.mp (hf hze)).resolve_left hzy
  · intro a b ih₁ ih₂ ρ F A hFA hρ hw
    have hρa : ∀ x ∈ a.names, ρ x ∈ F := fun x hx => hρ x (by simp [Raw.names, hx])
    by_cases hvar : ∃ x, b = .var x
    · obtain ⟨x, rfl⟩ := hvar
      obtain ⟨e, he, hp, hb, hf⟩ := ih₁ ρ F A hFA hρa hw.1
      have hx : ρ x ∈ F := hρ x (by simp [Raw.names])
      exact ⟨.app e (ρ x), .appVar he, hp, hb, Finset.insert_subset_iff.mpr ⟨hx, hf⟩⟩
    · obtain ⟨d, hd, hpd, hbd, hfd⟩ := ih₂ ρ F A hFA
        (fun x hx => hρ x (by simp [Raw.names, hx])) hw.2
      obtain ⟨e, he, hpe, hbe, hfe⟩ := ih₁ ρ F (A ∪ (binders d).toFinset)
        (hFA.trans Finset.subset_union_left) hρa hw.1
      obtain ⟨y, hy⟩ := (A ∪ (binders d ++ binders e).toFinset).exists_notMem
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hy
      refine ⟨.letrec (.cons y d .nil) (.app e y), .appLet (fun x hx => hvar ⟨x, hx⟩) he hd,
        ⟨⟨hpd, trivial⟩, hpe⟩, ?_, ?_⟩
      · simpa only [binders, bindingBinders, List.append_nil, List.cons_append] using
          (hbd.append hbe).cons hy.1 hy.2
      · intro z hz
        simp only [Expr.fv, Binds.fv, Binds.vars, List.toFinset_cons, List.toFinset_nil,
          Finset.union_empty, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hz
        rcases hz.1 with h | h | h
        · exact hfd h
        · exact (hz.2 (Or.inl h)).elim
        · exact hfe h
  · intro bs a ihBs ihA ρ F A hFA hρ hw
    obtain ⟨ps, hlen, hps⟩ := exists_fresh_list A bs.vars.length
    let ρ' := extend ρ (bs.vars.zip ps)
    let F' := F ∪ ps.toFinset
    have hρ' : ∀ x ∈ (Raw.letrec bs a).names, ρ' x ∈ F' := by
      intro x hx
      simpa only [ρ', F', List.map_snd_zip hlen.le] using
        (extend_mem (σ := bs.vars.zip ps) (hρ x hx))
    obtain ⟨ds, hds, hpd, hv, hbd, hfd⟩ := ihBs ρ' F' A ps hlen hps
      Finset.subset_union_right (fun x hx => hρ' x (by simp [Raw.names, hx])) hw.2.1
    obtain ⟨e, he, hpe, hbe, hfe⟩ := ihA ρ' F' (A ∪ ps.toFinset ∪ (bindingBinders ds).toFinset)
      ((Finset.union_subset_union hFA (fun _ hx => hx)).trans Finset.subset_union_left)
      (fun x hx => hρ' x (by simp [Raw.names, hx])) hw.2.2
    refine ⟨.letrec ds e, .letrec hds he, ⟨hpd, hpe⟩,
      hbd.append (hbe.mono (Finset.union_subset_union Finset.subset_union_left fun _ hx => hx)), ?_⟩
    intro z hz
    simp only [Expr.fv, hv, Finset.mem_sdiff] at hz
    exact (Finset.mem_union.mp (Finset.union_subset hfd hfe hz.1)).resolve_right hz.2
  · intro ρ F A ps hlen _ _ _ _
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero hlen
    subst ps
    exact ⟨.nil, .nil ρ, trivial, rfl, by simp [bindingBinders, FreshFor], Finset.empty_subset _⟩
  · intro x a bs ihA ihBs ρ F A ps hlen hps hpF hρ hw
    cases ps with
    | nil => simp [RawBinds.vars] at hlen
    | cons y ps =>
      have hyF : y ∈ F := hpF (by simp)
      obtain ⟨hyA, hpsA⟩ := Finset.disjoint_insert_left.mp
        (show Disjoint (insert y ps.toFinset) A by simpa using hps.2)
      obtain ⟨hyps, hpsN⟩ := List.nodup_cons.mp hps.1
      obtain ⟨e, he, hpe, hbe, hfe⟩ := ihA ρ F (A ∪ F) Finset.subset_union_right
        (fun z hz => hρ z (by simp [RawBinds.names, hz])) hw.1
      have htail : FreshFor ps (insert y A ∪ (binders e).toFinset) := by
        refine ⟨hpsN, Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
        · exact (Finset.disjoint_insert_left.mpr ⟨by simpa using hyps, hpsA.symm⟩).symm
        · exact hbe.2.symm.mono_left (fun z hz => Finset.mem_union_right _ (hpF (by simp [hz])))
      obtain ⟨ds, hds, hpd, hv, hbd, hfd⟩ := ihBs ρ F (insert y A ∪ (binders e).toFinset) ps
        (by simpa [RawBinds.vars] using hlen) htail (fun z hz => hpF (by simp [hz]))
        (fun z hz => hρ z (by simp [RawBinds.names, hz])) hw.2
      have hb := (hbe.mono (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right _ hyF, Finset.subset_union_left⟩)).append hbd
      refine ⟨.cons y e ds, .cons he hds, ⟨hpe, hpd⟩, by simp [Binds.vars, hv], ?_,
        Finset.union_subset hfe hfd⟩
      exact (hb.mono (Finset.subset_insert _ _)).cons hyA
        (hb.notMem (Finset.mem_insert_self _ _))

private theorem exists_normalization [Infinite V] (A : Finset V) (a : Raw V) (hw : a.WellFormed) :
    ∃ e : Expr V, Normalizes id a e ∧ Normalized e ∧
      Disjoint (binders e).toFinset (A ∪ a.names) := by
  obtain ⟨e, he, hp, hb, hf⟩ := normalize_term a id a.names (A ∪ a.names)
    Finset.subset_union_right (fun _ hx => hx) hw
  exact ⟨e, he, ⟨hp, hb.1, hb.2.mono_right (hf.trans Finset.subset_union_right)⟩, hb.2⟩

private theorem derivation_whnf {Γ Δ : Heap V} {e z : Expr V}
    (d : Derivation Γ e Δ z) : WHNF z := by
  induction d with
  | lam => exact ⟨_, _, rfl⟩
  | app _ _ _ ih => exact ih
  | var π _ _ _ _ ih =>
    obtain ⟨x, e, rfl⟩ := ih
    exact ⟨π x, e.map π, rfl⟩
  | letrec _ ih => exact ih

private theorem derivation_not_of_missing {Γ Δ : Heap V} {x : V} {z : Expr V}
    (h : Γ.lookup x = none) (d : Derivation Γ (.var x) Δ z) : False := by
  cases d with
  | var _ _ hlookup _ _ => simp [h] at hlookup

end

/-- **Launchbury's natural semantics for lazy evaluation.** Supply the normalizing
transformation and the judgment `Γ : e ⇓ Δ : z` of Launchbury, "A natural semantics
for lazy evaluation", POPL 1993, pp. 144–154, §§3.1–3.2 and Figure 1.

`normalize` renames all binders freshly and introduces a fresh recursive `let` for
non-variable arguments. `evaluate_iff` specifies exactly finite derivations of
Lambda, Application, Variable and Let on globally normalized configurations, with
partial-function heaps. Variable removes its binding during RHS evaluation,
shares the cached value `z`, and returns a separately freshened copy. Freshness is
global to the whole derivation; substitution replaces a name by a name only.
Results are lambda-only weak head normal forms, and missing bindings have no rule.
The infinite name supply is the source's implicit freshness convention. -/
public noncomputable def naturalSemantics (V : Type u) [DecidableEq V] [Infinite V] :
    NaturalSemantics V where
  normalize A a hw := Classical.indefiniteDescription _ (exists_normalization A a hw)
  evaluate Γ e Δ z := Good Γ e ∧ Good Δ z ∧ ∃ Γ' Δ', SameHeap Γ Γ' ∧ SameHeap Δ Δ' ∧
    ∃ d : Derivation Γ' e Δ' z, d.valid ∧ d.fresh
  evaluate_iff _ _ _ _ := Iff.rfl
  result_whnf _ _ _ _ := by
    rintro ⟨_, _, _, _, _, _, d, _, _⟩
    exact derivation_whnf d
  black_hole Γ x Δ z h := by
    rintro ⟨_, _, Γ', _, hΓ, _, d, _, _⟩
    exact derivation_not_of_missing ((hΓ x).symm.trans h) d

end Cslib.Languages.LambdaCalculus.CallByNeed.Launchbury
