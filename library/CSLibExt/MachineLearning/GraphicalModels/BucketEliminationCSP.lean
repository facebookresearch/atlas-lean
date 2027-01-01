/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.ConstraintWidth
public import CSLibExt.MachineLearning.GraphicalModels.BucketElimination

/-!
# Bucket elimination for binary CSPs (Dechter §2.1, Theorems 1–2)

Source semantics: binary constraint network with variables, finite domains,
and binary relations; adaptive consistency partitions relations into buckets,
eliminates from last to first, and reconstructs backtrack-free from first to
last. Target semantics: the same network compiled to one zero/one indicator
factor per listed directed arc over a general commutative semiring, evaluated
by the generic Atlas bucket-elimination operators.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GraphicalModels.BucketEliminationCSP

open Finset
open Cslib.Algorithms.Lean.ArcConsistency
open Cslib.MachineLearning.GraphicalModels.BucketElimination

variable {X D : Type*} [DecidableEq X] [DecidableEq D] [Fintype X]

/-- **OR/AND Boolean semiring.** Addition on this Boolean wrapper is OR and
multiplication is AND. -/
structure BoolSemiring where
  val : Bool
  deriving DecidableEq, Repr

namespace BoolSemiring

/-- False is the additive identity. -/
def zero : BoolSemiring := ⟨false⟩

/-- True is the multiplicative identity. -/
def one : BoolSemiring := ⟨true⟩

/-- Addition is disjunction. -/
def add (a b : BoolSemiring) : BoolSemiring := ⟨a.val || b.val⟩

/-- Multiplication is conjunction. -/
def mul (a b : BoolSemiring) : BoolSemiring := ⟨a.val && b.val⟩

instance : Zero BoolSemiring := ⟨zero⟩
instance : One BoolSemiring := ⟨one⟩
instance : Add BoolSemiring := ⟨add⟩
instance : Mul BoolSemiring := ⟨mul⟩

theorem add_assoc (a b c : BoolSemiring) : (a + b) + c = a + (b + c) := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  rcases c with ⟨cv⟩
  cases av <;> cases bv <;> cases cv <;> rfl

theorem zero_add (a : BoolSemiring) : 0 + a = a := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem add_zero (a : BoolSemiring) : a + 0 = a := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem add_comm (a b : BoolSemiring) : a + b = b + a := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  cases av <;> cases bv <;> rfl

theorem mul_assoc (a b c : BoolSemiring) : (a * b) * c = a * (b * c) := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  rcases c with ⟨cv⟩
  cases av <;> cases bv <;> cases cv <;> rfl

theorem one_mul (a : BoolSemiring) : 1 * a = a := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem mul_one (a : BoolSemiring) : a * 1 = a := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem mul_comm (a b : BoolSemiring) : a * b = b * a := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  cases av <;> cases bv <;> rfl

theorem zero_mul (a : BoolSemiring) : 0 * a = 0 := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem mul_zero (a : BoolSemiring) : a * 0 = 0 := by
  rcases a with ⟨av⟩
  cases av <;> rfl

theorem left_distrib (a b c : BoolSemiring) : a * (b + c) = a * b + a * c := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  rcases c with ⟨cv⟩
  cases av <;> cases bv <;> cases cv <;> rfl

theorem right_distrib (a b c : BoolSemiring) : (a + b) * c = a * c + b * c := by
  rcases a with ⟨av⟩
  rcases b with ⟨bv⟩
  rcases c with ⟨cv⟩
  cases av <;> cases bv <;> cases cv <;> rfl

/-- `1 + 1 = 1` in the OR/AND semiring, in contrast with XOR. -/
theorem one_add_one : (1 : BoolSemiring) + 1 = 1 := by rfl

/-- `0 + 0 = 0`. -/
theorem zero_add_zero : (0 : BoolSemiring) + 0 = 0 := by rfl

instance : CommSemiring BoolSemiring where
  add := add
  add_assoc := add_assoc
  zero := zero
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  mul := mul
  mul_assoc := mul_assoc
  one := one
  one_mul := one_mul
  mul_one := mul_one
  zero_mul := zero_mul
  mul_zero := mul_zero
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  left_distrib := left_distrib
  right_distrib := right_distrib
  natCast n := if n = 0 then zero else one
  natCast_zero := by rfl
  natCast_succ := by intro n; cases n <;> rfl
  mul_comm := mul_comm

/-- Coercion back to `Bool`. -/
def toBool (a : BoolSemiring) : Bool := a.val

theorem toBool_one : (1 : BoolSemiring).val = true := rfl

theorem toBool_zero : (0 : BoolSemiring).val = false := rfl

end BoolSemiring

/-- Per-variable domain subtype for a domain assignment `dom`. -/
abbrev Dom (dom : X → Finset D) (x : X) := ↥(dom x)

/-- Arc indicator factor over an arbitrary commutative semiring: `1` on allowed
pairs, `0` otherwise. Scope is exactly the two endpoints. -/
noncomputable def arcFactor {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) (e : X × X) :
    Factor (Dom dom) R where
  scope := {e.1, e.2}
  fn x := if P.allowed e.1 e.2 (x e.1).val (x e.2).val then 1 else 0

/-- One factor per listed arc, preserving repeats, reversed arcs and self-arcs. -/
noncomputable def cspFactors {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) : List (Factor (Dom dom) R) :=
  P.arcs.map (arcFactor P dom)

/-- Every compiled arc factor is well scoped. -/
theorem arcFactor_wellScoped {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) (e : X × X) :
    (arcFactor (R := R) P dom e).WellScoped := by
  unfold Factor.WellScoped
  intro x y h
  have h1 : x e.1 = y e.1 := h e.1 (by show e.1 ∈ (↑({e.1, e.2} : Finset X) : Set X); simp)
  have h2 : x e.2 = y e.2 := h e.2 (by show e.2 ∈ (↑({e.1, e.2} : Finset X) : Set X); simp)
  have v1 : (x e.1).val = (y e.1).val := congrArg Subtype.val h1
  have v2 : (x e.2).val = (y e.2).val := congrArg Subtype.val h2
  show (if P.allowed e.1 e.2 (x e.1).val (x e.2).val then (1 : R) else 0) = (if P.allowed e.1 e.2 (y e.1).val (y e.2).val then (1 : R) else 0)
  rw [v1, v2]

/-- All compiled factors are well scoped. -/
theorem cspFactors_wellScoped {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) :
    ∀ f ∈ cspFactors (R := R) P dom, f.WellScoped := by
  intro f hf
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hf
  exact arcFactor_wellScoped P dom e

/-- Each compiled factor scope is exactly the arc endpoints. -/
theorem arcFactor_scope {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) (e : X × X) :
    (arcFactor (R := R) P dom e).scope = {e.1, e.2} := by
  rfl

/-- Primal graph of the compiled factors equals the existing binary constraint
graph (loops excluded on both sides). -/
theorem primal_eq_constraintGraph {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) :
    primalGraph (cspFactors (R := R) P dom) =
      BinaryCSP.constraintGraph P := by
  ext x y
  constructor
  · rintro ⟨hne, f, hf, hx, hy⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    rw [arcFactor_scope] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    refine ⟨hne, ?_⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl (by simpa using he)
    · exact Or.inr (by simpa using he)
    · exact absurd rfl hne
  · rintro ⟨hne, hmem⟩
    refine ⟨hne, ?_⟩
    rcases hmem with h | h
    · exact ⟨_, List.mem_map.mpr ⟨(x, y), h, rfl⟩, by simp [arcFactor_scope], by simp [arcFactor_scope]⟩
    · exact ⟨_, List.mem_map.mpr ⟨(y, x), h, rfl⟩, by simp [arcFactor_scope], by simp [arcFactor_scope]⟩

/-- The general semiring full marginal is the sum over total dependent
assignments of the ordered product of arc indicators (every list occurrence
counts). -/
theorem fullMarginal_eq_sum_prod {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) :
    fullMarginal (cspFactors (R := R) P dom) =
      ∑ x : (∀ v, Dom dom v),
        ((P.arcs.map fun e =>
          (arcFactor (R := R) P dom e).fn x).prod) := by
  simp only [fullMarginal, cspFactors, List.map_map, Function.comp_def]

/-- **Cast solution count.** For every commutative semiring `R`, the full
marginal of `P`'s compiled factors is the number of total
domain-respecting assignments whose projections solve the original binary
network `P`, cast into `R`. This identity is derived here. -/
theorem fullMarginal_eq_card_solutions_cast {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) :
    fullMarginal (cspFactors (R := R) P dom) =
      ((Nat.card { x : (∀ v, Dom dom v) //
        IsSolution P dom (fun v => (x v).val) } : ℕ) : R) := by
  classical
  have hprod : ∀ x : ∀ v, Dom dom v,
      (P.arcs.map fun e => (arcFactor (R := R) P dom e).fn x).prod =
        if IsSolution P dom (fun v => (x v).val) then 1 else 0 := by
    intro x
    have haux : ∀ L : List (X × X), (L.map fun e => (arcFactor (R := R) P dom e).fn x).prod =
        if ∀ e ∈ L, P.allowed e.1 e.2 (x e.1).val (x e.2).val = true then 1 else 0 := by
      intro L
      induction L with
      | nil => simp
      | cons e L ih =>
        rw [List.map_cons, List.prod_cons, ih]
        change (if P.allowed e.1 e.2 (x e.1).val (x e.2).val then 1 else 0) * _ = _
        by_cases h : P.allowed e.1 e.2 (x e.1).val (x e.2).val = true <;> simp [h]
    rw [haux]
    exact if_congr ⟨fun h => ⟨fun v => (x v).2, h⟩, fun h => h.2⟩ rfl rfl
  rw [fullMarginal_eq_sum_prod]
  simp only [hprod]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Natural solution count.** The natural-valued full marginal of the
factors compiled from `P` is the cardinality of the total
domain-respecting assignments whose projected values solve `P`. The exact
count identity is derived here. -/
theorem nat_fullMarginal_eq_card_solutions
    (P : BinaryCSP X D) (dom : X → Finset D) :
    fullMarginal (cspFactors (R := ℕ) P dom) =
      Nat.card { x : (∀ v, Dom dom v) //
        IsSolution P dom (fun v => (x v).val) } :=
  fullMarginal_eq_card_solutions_cast P dom

/-- **Boolean satisfiability test.** The OR/AND full marginal is one iff
there is a free solution, an assignment `σ : X → D` meeting the domains
and every binary constraint of `P`. Source: R. Dechter, *Bucket
elimination: a unifying framework for reasoning*, Artificial Intelligence
113 (1999), 41–85, Theorem 1 (p. 46), for adaptive consistency; the
OR/AND-semiring formulation is derived here. -/
theorem bool_fullMarginal_eq_one_iff (P : BinaryCSP X D) (dom : X → Finset D) :
    fullMarginal (cspFactors (R := BoolSemiring) P dom) = 1 ↔
      ∃ σ : X → D, IsSolution P dom σ := by
  classical
  rw [fullMarginal_eq_card_solutions_cast, Nat.card_eq_fintype_card]
  change (if _ = 0 then BoolSemiring.zero else BoolSemiring.one) = BoolSemiring.one ↔ _
  split_ifs with h
  · refine iff_of_false (by decide) fun ⟨σ, hσ⟩ => ?_
    exact (Fintype.card_eq_zero_iff.1 h).false ⟨fun v => ⟨σ v, hσ.1 v⟩, hσ⟩
  · obtain ⟨x, hx⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h)
    exact iff_of_true rfl ⟨_, hx⟩

/-- **Empty domain forces zero.** If some variable has empty domain, the
Boolean full marginal equals zero. -/
theorem fullMarginal_zero_of_empty_domain (P : BinaryCSP X D)
    (dom : X → Finset D) (x₀ : X) (hempty : dom x₀ = ∅) :
    fullMarginal (cspFactors (R := BoolSemiring) P dom) = 0 := by
  have : IsEmpty (∀ v, Dom dom v) := ⟨fun x => by simpa [hempty] using (x x₀).2⟩
  exact Finset.sum_eq_zero fun x _ => isEmptyElim x

/-- **Bucket evaluation equals the marginal.** Over a commutative semiring
`R`, for every elimination order and every total domain-respecting
assignment `x`, the bucket evaluator equals the full marginal of the
compiled factors. -/
theorem bucketElim_eq_fullMarginal_csp {R : Type*} [CommSemiring R]
    (P : BinaryCSP X D) (dom : X → Finset D) (n : ℕ)
    (order : X ≃ Fin n) (x : ∀ v, Dom dom v) :
    bucketElim order (cspFactors (R := R) P dom) x =
      fullMarginal (cspFactors (R := R) P dom) := by
  exact bucketElim_eq_fullMarginal order (cspFactors_wellScoped P dom) x

/-- **Boolean bucket elimination decides.** For every elimination order and
every total domain-respecting assignment `x`, the Boolean bucket evaluator
on the compiled factors at `x` returns one iff there is a free solution,
an assignment `σ : X → D` meeting the domains and every binary constraint
of `P`. Source: R. Dechter, *Bucket elimination: a unifying framework for
reasoning*, Artificial Intelligence 113 (1999), 41–85, Theorem 1 (p. 46),
for adaptive consistency; the OR/AND-semiring formulation is derived here. -/
theorem bool_bucketElim_decides (P : BinaryCSP X D) (dom : X → Finset D)
    (n : ℕ) (order : X ≃ Fin n) (x : ∀ v, Dom dom v) :
    bucketElim order (cspFactors (R := BoolSemiring) P dom) x = 1 ↔
      ∃ σ : X → D, IsSolution P dom σ := by
  rw [bucketElim_eq_fullMarginal_csp]
  exact bool_fullMarginal_eq_one_iff P dom

/-- Prefix-satisfiability predicate: every bucket of rank `< j` evaluates to
one at the total assignment `x`. Higher coordinates of `x` merely pad. -/
def PrefixSat (P : BinaryCSP X D) (dom : X → Finset D) (n : ℕ)
    (order : X ≃ Fin n) (x : ∀ v, Dom dom v) (j : ℕ) : Prop :=
  ∀ w : X, (order w).val < j →
    ∀ f ∈ bucket order (cspFactors (R := BoolSemiring) P dom) w,
    f.fn x = 1

/-- General bucket placement: an original input factor whose scope maximum is
`v` lies in the actual stored bucket of `v`. Membership here is membership in
the original input factor list, as opposed to a generated message. -/
theorem mem_bucket_of_original_mem {W : Type*} {E : W → Type*} {S : Type*}
    [DecidableEq W] [Fintype W] [∀ w, DecidableEq (E w)] [∀ w, Fintype (E w)]
    [CommSemiring S]
    (n : ℕ) (order : W ≃ Fin n) (F : List (Factor E S))
    (f : Factor E S) (v : W)
    (hmem : f ∈ F) (hscope : v ∈ f.scope)
    (hmax : ∀ w ∈ f.scope, (order w).val ≤ (order v).val) :
    f ∈ bucket order F v := by
  refine List.mem_filter.2 ⟨?_, decide_eq_true hscope⟩
  have key : ∀ L : List (Fin n), (∀ i ∈ L, order v < i) → ∀ P : List (Factor E S), f ∈ P →
      f ∈ L.foldl (fun P i => eliminate (order.symm i) P) P := by
    intro L
    induction L with
    | nil => exact fun _ P hP => hP
    | cons hd tl ih =>
      intro hL P hP
      refine ih (fun i hi => hL i (List.mem_cons_of_mem _ hi)) _ (List.mem_append_left _
        (List.mem_filter.2 ⟨hP, decide_eq_true fun h => ?_⟩))
      have hle := hmax _ h
      rw [order.apply_symm_apply] at hle
      exact absurd (hL hd List.mem_cons_self) (not_lt.2 hle)
  exact key _ (fun i hi => of_decide_eq_true (List.mem_filter.1 hi).2) F hmem

/-- Generic prefix-satisfiability predicate for arbitrary well-scoped
OR/AND factors: every stored bucket of rank `< j` evaluates to one at `x`. -/
def GenericPrefixSat {W : Type*} {E : W → Type*}
    [DecidableEq W] [Fintype W] [∀ w, DecidableEq (E w)] [∀ w, Fintype (E w)]
    (n : ℕ) (order : W ≃ Fin n) (F : List (Factor E BoolSemiring))
    (x : ∀ v, E v) (j : ℕ) : Prop :=
  ∀ w : W, (order w).val < j →
    ∀ f ∈ bucket order F w, f.fn x = 1

/-- Every element of the OR/AND semiring is `0` or `1`. -/
private theorem BoolSemiring.eq_zero_or_eq_one (b : BoolSemiring) : b = 0 ∨ b = 1 := by
  rcases b with ⟨bv⟩
  exact (Bool.dichotomy bv).imp (congrArg BoolSemiring.mk) (congrArg BoolSemiring.mk)

/-- If the product of a list of OR/AND semiring elements is `1`, then every
element of the list is `1`. -/
private theorem BoolSemiring.eq_one_of_mem_of_prod_eq_one {L : List BoolSemiring}
    {b : BoolSemiring} (h : L.prod = 1) (hb : b ∈ L) : b = 1 := by
  refine b.eq_zero_or_eq_one.resolve_left fun h0 => ?_
  rw [List.prod_eq_zero (h0 ▸ hb)] at h
  exact absurd h (by decide)

/-- **Generic one-step extension.** Given well-scoped OR/AND factors with
full marginal one, an order, a variable `v`, and a total assignment
satisfying all stored buckets of rank strictly below the rank of `v`,
some value in the domain of `v` makes the updated assignment satisfy all
stored buckets of rank at most the rank of `v`. Only the backtrack-free
principle is credited to Dechter (1999), Theorem 1 (p. 46). -/
theorem exists_update_generic_prefix {W : Type*} {E : W → Type*}
    [DecidableEq W] [Fintype W] [∀ w, DecidableEq (E w)] [∀ w, Fintype (E w)]
    (n : ℕ) (order : W ≃ Fin n) (F : List (Factor E BoolSemiring))
    (hwell : ∀ f ∈ F, f.WellScoped)
    (x : ∀ v, E v) (v : W)
    (hsucc : fullMarginal F = 1)
    (hpre : GenericPrefixSat n order F x (order v).val) :
    ∃ y : E v, GenericPrefixSat n order F (Function.update x v y)
      ((order v).val + 1) := by
  have hPendingWell : ∀ (u : W) (f : Factor E BoolSemiring),
      f ∈ pendingAt order F u → f.WellScoped := by
    have hall : ∀ (L : List (Fin n)) (P : List (Factor E BoolSemiring)),
        (∀ g ∈ P, g.WellScoped) →
        ∀ g ∈ L.foldl (fun P i => eliminate (order.symm i) P) P, g.WellScoped := by
      intro L
      induction L with
      | nil => exact fun P hP => hP
      | cons hd tl ih =>
        refine fun P hP => ih _ fun g hg => ?_
        rcases List.mem_append.1 hg with hg | hg
        · exact hP g (List.mem_of_mem_filter hg)
        · rw [List.mem_singleton.1 hg]
          exact wellScoped_message _ fun g hg => hP g (List.mem_of_mem_filter hg)
    exact fun u => hall _ F hwell
  let step : List (Factor E BoolSemiring) → Fin n → List (Factor E BoolSemiring) :=
    fun P i => eliminate (order.symm i) P
  have hAfterStep : ∀ f ∈ eliminate v (pendingAt order F v), f.fn x = 1 := by
    -- A factor pending at some stage is in a later bucket or survives to the end.
    have key : ∀ (l : List (Fin n)) (P : List (Factor E BoolSemiring)), l.Pairwise (· > ·) →
        (∀ f ∈ l.foldl step P, f.fn x = 1) →
        (∀ i ∈ l, ∀ f ∈ (l.filter fun j => i < j).foldl step P,
          order.symm i ∈ f.scope → f.fn x = 1) → ∀ f ∈ P, f.fn x = 1 := by
      intro l
      induction l with
      | nil => exact fun P _ h _ => h
      | cons a l ih =>
        intro P hp hfin hb f hf
        rw [List.pairwise_cons] at hp
        by_cases hs : order.symm a ∈ f.scope
        · refine hb a List.mem_cons_self f ?_ hs
          rwa [List.filter_eq_nil_iff.2]
          simp only [List.mem_cons, decide_eq_true_eq, not_lt]
          rintro i (rfl | hi)
          exacts [le_rfl, (hp.1 i hi).le]
        · refine ih (step P a) hp.2 hfin (fun i hi g hg => hb i (List.mem_cons_of_mem _ hi) g ?_) f
            (List.mem_append_left _ (List.mem_filter.2 ⟨hf, decide_eq_true hs⟩))
          rwa [List.filter_cons_of_pos (by simpa using hp.1 i hi), List.foldl_cons]
    obtain ⟨A, B, hAB⟩ := List.append_of_mem
      (List.mem_reverse.2 (List.mem_finRange (order v)))
    have hdesc : (List.finRange n).reverse.Pairwise (· > ·) :=
      List.pairwise_reverse.2 (List.pairwise_lt_finRange n)
    rw [hAB, List.pairwise_append, List.pairwise_cons] at hdesc
    obtain ⟨-, ⟨hB, hBp⟩, hA⟩ := hdesc
    have hP : pendingAt order F v = A.foldl step F := by
      unfold pendingAt
      rw [hAB, List.filter_append, List.filter_cons_of_neg (by simp),
        List.filter_eq_self.2 fun a ha => decide_eq_true (hA a ha _ List.mem_cons_self),
        List.filter_eq_nil_iff.2 fun b hb => by simpa using (hB b hb).le, List.append_nil]
    refine key B _ hBp (fun f hf => ?_) fun i hi f hf hs => ?_
    · have heq := bucketElim_eq_fullMarginal order hwell x
      rw [hsucc] at heq
      refine BoolSemiring.eq_one_of_mem_of_prod_eq_one heq (List.mem_map_of_mem ?_)
      change f ∈ (List.finRange n).reverse.foldl step F
      rw [hAB, List.foldl_append, List.foldl_cons, ← hP]
      simpa only [step, order.symm_apply_apply] using hf
    · refine hpre (order.symm i) (by simpa using hB i hi) f
        (List.mem_filter.2 ⟨?_, decide_eq_true hs⟩)
      change f ∈ ((List.finRange n).reverse.filter fun j => order (order.symm i) < j).foldl step F
      rw [order.apply_symm_apply, hAB, List.filter_append,
        List.filter_cons_of_pos (by simpa using hB i hi), List.filter_eq_self.2 fun a ha =>
          decide_eq_true (hA a ha i (List.mem_cons_of_mem _ hi)), List.foldl_append,
        List.foldl_cons, ← hP]
      simpa only [step, order.symm_apply_apply] using hf
  have hWitness : ∀ (B : List (Factor E BoolSemiring)) (u : W) (y : ∀ v, E v),
      (message u B).fn y = 1 → ∃ a : E u, ∀ f ∈ B, f.fn (Function.update y u a) = 1 := by
    intro B u y h1
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne (by decide))
    exact ⟨a, fun f hf => BoolSemiring.eq_one_of_mem_of_prod_eq_one
      ((BoolSemiring.eq_zero_or_eq_one _).resolve_left ha) (List.mem_map_of_mem hf)⟩
  have hmsg_mem : message v (bucket order F v) ∈ eliminate v (pendingAt order F v) := by
    unfold eliminate bucket
    simp
  have hmsg_one : (message v (bucket order F v)).fn x = 1 := hAfterStep _ hmsg_mem
  obtain ⟨y, hy⟩ := hWitness (bucket order F v) v x hmsg_one
  refine ⟨y, fun w hw f hf => ?_⟩
  by_cases heq : w = v
  · subst heq
    exact hy f hf
  · have hne_o : order w ≠ order v := fun h => heq (order.injective h)
    have hle' : (order w).val ≤ (order v).val := Nat.le_of_lt_succ hw
    have hlt : (order w).val < (order v).val :=
      lt_of_le_of_ne hle' (fun hval => hne_o (Fin.ext hval))
    have hpre1 : f.fn x = 1 := hpre w hlt f hf
    have hfP : f ∈ pendingAt order F w := (List.mem_filter.mp hf).1
    have hws := hPendingWell w f hfP
    have hagree : ∀ i ∈ (↑f.scope : Set W), Function.update x v y i = x i := by
      intro i hi
      have hiF : i ∈ f.scope := Finset.mem_coe.mp hi
      have hle := order_le_of_mem_scope_of_mem_pendingAt order F hfP hiF
      have hval_le : (order i).val ≤ (order w).val := by exact_mod_cast hle
      have hne : i ≠ v := by
        intro hcon
        subst hcon
        omega
      exact Function.update_of_ne hne _ _
    have hkeep : f.fn (Function.update x v y) = f.fn x := hws hagree
    rw [hkeep]
    exact hpre1

/-- **Relational one-step extension.** If the Boolean full marginal of `P`'s
compiled factors is one, then for any elimination order, variable `v`, and
total assignment `x` satisfying each stored bucket strictly below `v`'s
rank, some `y` in the domain of `v` makes `Function.update x v y` satisfy
every stored bucket of rank at most that of `v`. Source: Dechter (1999),
Theorem 1 (p. 46), for backtrack-freeness. -/
theorem extend_prefix (P : BinaryCSP X D) (dom : X → Finset D) (n : ℕ)
    (order : X ≃ Fin n) (x : ∀ v, Dom dom v) (v : X)
    (hsucc : fullMarginal (cspFactors (R := BoolSemiring) P dom) = 1)
    (hpre : PrefixSat P dom n order x (order v).val) :
    ∃ y : Dom dom v, PrefixSat P dom n order (Function.update x v y)
      ((order v).val + 1) := by
  have hpre' : GenericPrefixSat n order (cspFactors (R := BoolSemiring) P dom) x
      (order v).val := hpre
  have hgen := exists_update_generic_prefix n order
    (cspFactors (R := BoolSemiring) P dom) (cspFactors_wellScoped P dom) x v
    hsucc hpre'
  obtain ⟨y, hy⟩ := hgen
  exact ⟨y, hy⟩

/-- Let `x` be a domain-respecting assignment such that every factor in every
stored bucket of `P`'s compiled OR/AND factors evaluates to `1` at `x`. If `e`
is listed in `P.arcs` and `v` is an endpoint of `e` whose rank under `order` is
at least the ranks of both endpoints of `e`, then `x` satisfies the constraint
of `e`. -/
private theorem allowed_of_prefixSat_of_maxRank_endpoint (P : BinaryCSP X D)
    (dom : X → Finset D) (n : ℕ) (order : X ≃ Fin n) (x : ∀ v, Dom dom v)
    (h : PrefixSat P dom n order x n) {e : X × X} (he : e ∈ P.arcs) (v : X)
    (hv : v = e.1 ∨ v = e.2)
    (hrank : (order e.1).val ≤ (order v).val ∧ (order e.2).val ≤ (order v).val) :
    P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) = true := by
  have hmem : arcFactor (R := BoolSemiring) P dom e ∈ cspFactors (R := BoolSemiring) P dom := List.mem_map.mpr ⟨e, he, rfl⟩
  have hscope : v ∈ (arcFactor (R := BoolSemiring) P dom e).scope := by
    rw [arcFactor_scope]
    rcases hv with rfl | rfl <;> simp
  have hmax : ∀ w ∈ (arcFactor (R := BoolSemiring) P dom e).scope, (order w).val ≤ (order v).val := by
    intro w hw
    rw [arcFactor_scope] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hrank.1
    · exact hrank.2
  have hB := mem_bucket_of_original_mem n order _ _ v hmem hscope hmax
  have hlt : (order v).val < n := (order v).2
  have hfn : (arcFactor (R := BoolSemiring) P dom e).fn x = 1 := h v hlt _ hB
  have heq : (arcFactor (R := BoolSemiring) P dom e).fn x = (if P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) then (1 : BoolSemiring) else 0) := rfl
  rw [heq] at hfn
  cases hc : P.allowed e.1 e.2 ((x e.1).val) ((x e.2).val) with
  | false =>
    simp [hc] at hfn
    have h01 : (0 : BoolSemiring) ≠ 1 := by decide
    exact absurd hfn h01
  | true =>
    rfl

/-- **Full prefix gives a solution.** A total assignment satisfying all
stored bucket conditions through the full prefix projects to a solution of
the original binary CSP within `dom`. Source: Dechter (1999), Theorem 1
(p. 46), for backtrack-freeness. -/
theorem prefixSat_full_isSolution (P : BinaryCSP X D) (dom : X → Finset D)
    (n : ℕ) (order : X ≃ Fin n) (x : ∀ v, Dom dom v)
    (h : PrefixSat P dom n order x n) :
    IsSolution P dom (fun v => (x v).val) := by
  constructor
  · intro v
    exact (x v).property
  · intro e he
    rcases le_total (order e.2).val (order e.1).val with hcmp | hle
    · exact allowed_of_prefixSat_of_maxRank_endpoint P dom n order x h he e.1 (Or.inl rfl)
        ⟨le_rfl, hcmp⟩
    · exact allowed_of_prefixSat_of_maxRank_endpoint P dom n order x h he e.2 (Or.inr rfl)
        ⟨hle, le_rfl⟩

/-- **Charged-time bound.** For every elimination order `order`, every total
assignment `x`, and every natural `k` bounding each domain size,
`bucketElimM`'s running time on the compiled OR/AND factors is at most
`(m + 2n) * k ^ (w + 1) + (m + n)`, where `n` is the number of variables,
`m` is the number of listed arcs (length of the arc list), and `w` is the
induced width of `P`'s constraint graph along this very order. Source:
Dechter (1999), Theorem 2 (p. 46), gives the asymptotic bound
`O(n exp(w*(d)))`; the explicit operation bound is derived here. -/
theorem bucketElimM_time_csp (P : BinaryCSP X D) (dom : X → Finset D) (n : ℕ)
    (order : X ≃ Fin n) (x : ∀ v, Dom dom v) {k : ℕ}
    (hk : ∀ v, Fintype.card (Dom dom v) ≤ k) :
    (bucketElimM order (cspFactors (R := BoolSemiring) P dom) x).time ≤
      (P.arcs.length + 2 * n) *
        k ^ (SimpleGraph.inducedWidth order (BinaryCSP.constraintGraph P) + 1) +
        (P.arcs.length + n) := by
  have h := bucketElimM_time_le order (cspFactors (R := BoolSemiring) P dom) x hk
  have hlen : (cspFactors (R := BoolSemiring) P dom).length = P.arcs.length := by simp [cspFactors]
  rw [hlen, primal_eq_constraintGraph P dom] at h
  exact h

end Cslib.MachineLearning.GraphicalModels.BucketEliminationCSP
