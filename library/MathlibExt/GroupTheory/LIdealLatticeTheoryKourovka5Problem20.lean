/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Computability.RE
import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Undecidability of the theory of `l`-ideal lattices (Kourovka Notebook Problem 5.20)

Ordered by inclusion, the `l`-ideals of a lattice-ordered abelian group form a lattice. No algorithm
decides which first-order sentences hold in all lattices of this kind:
`lIdealLatticeTheoryDecidable_refuted`.

A lattice-ordered abelian group is a commutative group with a lattice order invariant under
multiplication (`CommGroup`, `Lattice`, `IsOrderedMonoid`). Its `l`-ideals are the solid subgroups
(`|b| ≤ |a|` and `a ∈ H` imply `b ∈ H`, with `|a| = mabs a`), which in the abelian case are exactly
the convex `l`-subgroups. Sentences use the order `≤` only, since `⊔` and `⊓` are definable from it.
Decidability is `ComputablePred` on codes of sentences in prenex normal form with a matrix in
conjunctive normal form; every first-order sentence is effectively equivalent to such a code and
every code is a sentence, so decidability does not depend on the coding.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, Archive of Solved Problems, Problem 5.20 (A. I. Kokorin)
(not read; unverified). UnsolvedMath record UM-00700304 (`KOU-5.20`), dataset ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.LIdealLatticeTheoryKourovka5Problem20Wanted

@[expose] public section

/-- `H` is an `l`-ideal of the lattice-ordered abelian group `G`: a subgroup that is solid
(`|b| ≤ |a|` and `a ∈ H` imply `b ∈ H`). In an abelian `l`-group these are exactly the convex
`l`-subgroups. -/
def IsLIdeal {G : Type} [CommGroup G] [Lattice G] (H : Subgroup G) : Prop :=
  ∀ a ∈ H, ∀ b : G, mabs b ≤ mabs a → b ∈ H

/-- A quantifier-free formula of the language of lattices (with the order `≤`; the operations `⊔`
and `⊓` are definable) in conjunctive normal form: clauses of literals `(true, (i, j))` (meaning
`xᵢ ≤ xⱼ`) or `(false, (i, j))` (meaning `¬ xᵢ ≤ xⱼ`). -/
abbrev CNF := List (List (Bool × (ℕ × ℕ)))

/-- `realizeFrom M qs k x`: the formula with quantifier prefix `qs` (`true` for `∀`, `false` for
`∃`), binding `x_k, x_(k+1), …` in order and ranging over the `l`-ideals of `G` ordered by
inclusion, followed by the matrix `M`, holds under the assignment `x`. -/
def realizeFrom {G : Type} [CommGroup G] [Lattice G] (M : CNF) :
    List Bool → ℕ → (ℕ → Subgroup G) → Prop
  | [], _, x => ∀ c ∈ M, ∃ l ∈ c, (x l.2.1 ≤ x l.2.2 ↔ l.1 = true)
  | true :: qs, k, x =>
      ∀ H : Subgroup G, IsLIdeal H → realizeFrom M qs (k + 1) (Function.update x k H)
  | false :: qs, k, x =>
      ∃ H : Subgroup G, IsLIdeal H ∧ realizeFrom M qs (k + 1) (Function.update x k H)

/-- A first-order sentence of the language of lattices, coded in prenex normal form (a quantifier
prefix binding `x₀, x₁, …` in order and a matrix in conjunctive normal form); variables not bound
by the prefix are read as the least `l`-ideal `{1}`. -/
abbrev LatticeSentence := List Bool × CNF

/-- The sentence `φ` holds in the lattice of `l`-ideals of `G`. -/
def LatticeSentence.HoldsIn (φ : LatticeSentence) (G : Type) [CommGroup G] [Lattice G] : Prop :=
  realizeFrom (G := G) φ.2 φ.1 0 (fun _ => ⊥)

/-- **Kourovka Problem 5.20, as a proposition.** Some algorithm decides, for every coded sentence
`φ`, whether `φ` holds in the lattice of `l`-ideals of every lattice-ordered abelian group. -/
def lIdealLatticeTheoryDecidable : Prop :=
  ComputablePred fun φ : LatticeSentence =>
    ∀ (G : Type) [CommGroup G] [Lattice G] [IsOrderedMonoid G], φ.HoldsIn G

end

/-
Overview of the proof. A finite list of conditions on six `l`-ideals, `Rules`, makes certain coatoms
of the lattice a copy of the naturals (`Rules.exists_standard`) on which every partial recursive
function is definable (`def_of_partrec`), and an explicit lattice-ordered group satisfies them
(`rules_model`). So one formula says that the program numbered by a given coatom halts
(`exists_query`). The sentence for the program `k` adds only that the longest chain above the last
of the six `l`-ideals has `k` steps, and is computed from `k` (`primrec_sentence`).
-/

/-! ### Order formulas and their prenex codes -/

section Prenex

-- Formulas in the order, with named variables.
private inductive Fml
  | le (i j : ℕ)
  | not (φ : Fml)
  | or (φ ψ : Fml)
  | all (i : ℕ) (φ : Fml)

variable {L : Type} [PartialOrder L]

-- The truth of a formula in an ordered set, under an assignment.
private def Fml.Holds : Fml → (ℕ → L) → Prop
  | .le i j, x => x i ≤ x j
  | .not φ, x => ¬ φ.Holds x
  | .or φ ψ, x => φ.Holds x ∨ ψ.Holds x
  | .all i φ, x => ∀ a, φ.Holds (Function.update x i a)

private abbrev Literal := Bool × (ℕ × ℕ)

private def LitHolds (x : ℕ → L) (l : Literal) : Prop := x l.2.1 ≤ x l.2.2 ↔ l.1 = true

private def MatHolds (M : CNF) (x : ℕ → L) : Prop := ∀ c ∈ M, ∃ l ∈ c, LitHolds x l

-- `realizeFrom` over an arbitrary ordered set.
private def Run (M : CNF) : List Bool → ℕ → (ℕ → L) → Prop
  | [], _, x => MatHolds M x
  | true :: qs, k, x => ∀ a, Run M qs (k + 1) (Function.update x k a)
  | false :: qs, k, x => ∃ a, Run M qs (k + 1) (Function.update x k a)

-- All variables of the matrix are below `n`.
private def Bounded (M : CNF) (n : ℕ) : Prop := ∀ c ∈ M, ∀ l ∈ c, l.2.1 < n ∧ l.2.2 < n

private def orCNF (M N : CNF) : CNF := M.flatMap fun c => N.map fun d => c ++ d

private def negCNF : CNF → CNF
  | [] => [[]]
  | c :: M => orCNF (c.map fun l => [(!l.1, l.2)]) (negCNF M)

private theorem litHolds_neg {x : ℕ → L} {l : Literal} :
    LitHolds x (!l.1, l.2) ↔ ¬ LitHolds x l := by
  rcases l with ⟨_ | _, i, j⟩ <;> simp [LitHolds]

private theorem matHolds_or {M N : CNF} {x : ℕ → L} :
    MatHolds (orCNF M N) x ↔ MatHolds M x ∨ MatHolds N x := by
  simp only [MatHolds, orCNF, List.mem_flatMap, List.mem_map]
  constructor
  · intro h
    by_contra! hc
    obtain ⟨⟨c, hc, h1⟩, ⟨d, hd, h2⟩⟩ := hc
    obtain ⟨l, hl, hl'⟩ := h _ ⟨c, hc, d, hd, rfl⟩
    exact (List.mem_append.mp hl).elim (fun hl => h1 l hl hl') fun hl => h2 l hl hl'
  · rintro (h | h) _ ⟨c, hc, d, hd, rfl⟩
    · exact (h c hc).imp fun l hl => ⟨List.mem_append_left _ hl.1, hl.2⟩
    · exact (h d hd).imp fun l hl => ⟨List.mem_append_right _ hl.1, hl.2⟩

private theorem matHolds_neg {M : CNF} {x : ℕ → L} : MatHolds (negCNF M) x ↔ ¬ MatHolds M x := by
  induction M with
  | nil => simp [MatHolds, negCNF]
  | cons c M ih =>
    have h : MatHolds (c.map fun l => [(!l.1, l.2)]) x ↔ ¬ ∃ l ∈ c, LitHolds x l := by
      simp only [MatHolds, List.forall_mem_map, List.mem_singleton, exists_eq_left, litHolds_neg,
        not_exists, not_and]
    rw [negCNF, matHolds_or, ih, h, ← not_and_or]
    exact not_congr (List.forall_mem_cons (p := fun c => ∃ l ∈ c, LitHolds x l)).symm

private theorem Bounded.mono {M : CNF} {m n : ℕ} (h : Bounded M m) (hmn : m ≤ n) : Bounded M n :=
  fun c hc l hl => ⟨(h c hc l hl).1.trans_le hmn, (h c hc l hl).2.trans_le hmn⟩

private theorem Bounded.or {M N : CNF} {n : ℕ} (hM : Bounded M n) (hN : Bounded N n) :
    Bounded (orCNF M N) n := by
  simp only [Bounded, orCNF, List.mem_flatMap, List.mem_map]
  rintro _ ⟨c, hc, d, hd, rfl⟩ l hl
  exact (List.mem_append.mp hl).elim (hM c hc l) (hN d hd l)

private theorem Bounded.neg {M : CNF} {n : ℕ} (h : Bounded M n) : Bounded (negCNF M) n := by
  induction M with
  | nil => simp [Bounded, negCNF]
  | cons c M ih =>
    refine Bounded.or (fun d hd l hl => ?_) (ih fun d hd => h d (List.mem_cons_of_mem c hd))
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
    rw [List.mem_singleton.mp hl]
    exact h c List.mem_cons_self m hm

private theorem run_neg {M : CNF} (qs : List Bool) (k : ℕ) (x : ℕ → L) :
    Run (negCNF M) (qs.map (! ·)) k x ↔ ¬ Run M qs k x := by
  induction qs generalizing k x with
  | nil => exact matHolds_neg
  | cons q qs ih => cases q <;> simp [Run, ih]

private theorem matHolds_or_run {M N : CNF} (qs : List Bool) {k : ℕ} (h : Bounded M k)
    (x : ℕ → L) : Run (orCNF M N) qs k x ↔ MatHolds M x ∨ Run N qs k x := by
  induction qs generalizing k x with
  | nil => exact matHolds_or
  | cons q qs ih =>
    have key : ∀ a, Run (orCNF M N) qs (k + 1) (Function.update x k a) ↔
        MatHolds M x ∨ Run N qs (k + 1) (Function.update x k a) := fun a => by
      rw [ih (h.mono (Nat.le_succ k))]
      refine or_congr_left (forall₂_congr fun c hc => exists_congr fun l =>
        and_congr_right fun hl => ?_)
      rw [LitHolds, Function.update_of_ne (h c hc l hl).1.ne,
        Function.update_of_ne (h c hc l hl).2.ne, LitHolds]
    have : Nonempty L := ⟨x 0⟩
    cases q
    · simp only [Run, key, exists_or, exists_const]
    · simp only [Run, key, forall_or_left]

-- The second prefix may be read after the first when its formula only depends on earlier variables.
private theorem run_or {M N : CNF} (qs rs : List Bool) {k : ℕ} (hM : Bounded M (k + qs.length))
    {P : (ℕ → L) → Prop} (hP : ∀ x y : ℕ → L, (∀ i < k, x i = y i) → (P x ↔ P y))
    (hN : ∀ x, Run N rs (k + qs.length) x ↔ P x) (x : ℕ → L) :
    Run (orCNF M N) (qs ++ rs) k x ↔ Run M qs k x ∨ P x := by
  induction qs generalizing k x with
  | nil => exact (matHolds_or_run rs hM x).trans (or_congr_right (hN x))
  | cons q qs ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at hM hN
    have key : ∀ a, Run (orCNF M N) (qs ++ rs) (k + 1) (Function.update x k a) ↔
        Run M qs (k + 1) (Function.update x k a) ∨ P x := fun a => by
      rw [ih hM (fun x y h => hP x y fun i hi => h i (hi.trans (Nat.lt_succ_self k))) hN,
        hP _ x fun i hi => Function.update_of_ne hi.ne a x]
    have : Nonempty L := ⟨x 0⟩
    cases q
    · simp only [List.cons_append, Run, key, exists_or, exists_const]
    · simp only [List.cons_append, Run, key, forall_or_right]

-- Every formula has a prenex code, whose bound variables start at any given index `k` above the
-- places `σ i` of the free variables.
private theorem exists_prenex (φ : Fml) : ∀ (σ : ℕ → ℕ) (k : ℕ), (∀ i, σ i < k) →
    ∃ (qs : List Bool) (M : CNF), Bounded M (k + qs.length) ∧
      ∀ (L : Type) [PartialOrder L] (x : ℕ → L), Run M qs k x ↔ φ.Holds (x ∘ σ) := by
  induction φ with
  | le i j =>
    refine fun σ k h => ⟨[], [[(true, (σ i, σ j))]], ?_, fun L _ x => ?_⟩
    · simp [Bounded, h]
    · simp [Run, MatHolds, LitHolds, Fml.Holds]
  | not φ ih =>
    intro σ k h
    obtain ⟨qs, M, hM, hr⟩ := ih σ k h
    exact ⟨qs.map (! ·), negCNF M, by simpa using hM.neg, fun L _ x =>
      (run_neg qs k x).trans (not_congr (hr L x))⟩
  | or φ ψ ih1 ih2 =>
    intro σ k h
    obtain ⟨qs, M, hM, hr⟩ := ih1 σ k h
    obtain ⟨rs, N, hN, hs⟩ := ih2 σ (k + qs.length) fun i => (h i).trans_le (Nat.le_add_right _ _)
    rw [Nat.add_assoc, ← List.length_append] at hN
    refine ⟨qs ++ rs, orCNF M N, (hM.mono ?_).or hN, fun L _ x => ?_⟩
    · rw [List.length_append]
      omega
    · refine (run_or qs rs hM (fun x y hxy => ?_) (hs L) x).trans (or_congr_left (hr L x))
      rw [show x ∘ σ = y ∘ σ from funext fun i => hxy _ (h i)]
  | all i φ ih =>
    intro σ k h
    obtain ⟨qs, M, hM, hr⟩ := ih (Function.update σ i k) (k + 1) fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · rw [Function.update_of_ne hj]
        exact (h j).trans (Nat.lt_succ_self k)
    refine ⟨true :: qs, M, by rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm],
      fun L _ x => forall_congr' fun a => ?_⟩
    refine (hr L _).trans (iff_of_eq (congrArg _ (funext fun j => ?_)))
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj, Function.update_of_ne (h j).ne]

private def Fml.and (φ ψ : Fml) : Fml := .not (.or (.not φ) (.not ψ))
private def Fml.imp (φ ψ : Fml) : Fml := .or (.not φ) ψ
private def Fml.ex (i : ℕ) (φ : Fml) : Fml := .not (.all i (.not φ))

section Holds
variable {φ ψ : Fml} {x : ℕ → L} {i j : ℕ}

private theorem holds_le : (Fml.le i j).Holds x ↔ x i ≤ x j := Iff.rfl

private theorem holds_not : φ.not.Holds x ↔ ¬ φ.Holds x := Iff.rfl

private theorem holds_or : (φ.or ψ).Holds x ↔ φ.Holds x ∨ ψ.Holds x := Iff.rfl

private theorem holds_all : (Fml.all i φ).Holds x ↔ ∀ a, φ.Holds (Function.update x i a) := Iff.rfl

private theorem holds_and : (φ.and ψ).Holds x ↔ φ.Holds x ∧ ψ.Holds x := by
  simp only [Fml.and, holds_not, holds_or, not_or, not_not]

private theorem holds_imp : (φ.imp ψ).Holds x ↔ (φ.Holds x → ψ.Holds x) := by
  rw [Fml.imp, holds_or, holds_not, imp_iff_not_or]

private theorem holds_ex : (Fml.ex i φ).Holds x ↔ ∃ a, φ.Holds (Function.update x i a) := by
  simp only [Fml.ex, holds_not, holds_all, not_forall, not_not]

end Holds

end Prenex

/-! ### Points, incidence and second-order arithmetic in an ordered set -/

section Points
variable {L : Type} [PartialOrder L]

-- `x` is maximal among the elements other than the largest one.
private def Coatom (x : L) : Prop := (∃ y, ¬ y ≤ x) ∧ ∀ y, x ≤ y → y ≤ x ∨ ∀ z, z ≤ y

-- The points of `N` are the coatoms above it.
private def Pt (N v : L) : Prop := N ≤ v ∧ Coatom v

-- The points `u` and `v` are joined inside `W`: they are not separated by two disjoint elements
-- that together cover `W`.
private def Adj (W u v : L) : Prop :=
  ∀ a b : L, (∀ z, z ≤ a → z ≤ b → ∀ t, z ≤ t) → (∀ z, a ≤ z → b ≤ z → W ≤ z) → a ≤ u ∨ b ≤ v

-- The binary relation coded by `y`: some point of `Q` above `y` is joined to `u` inside `W₁` and
-- to `v` inside `W₂`.
private def Rel (Q W₁ W₂ y u v : L) : Prop :=
  ∃ q, Pt Q q ∧ y ≤ q ∧ Adj W₁ q u ∧ Adj W₂ q v

-- The points of `N` are a copy `e` of the naturals, all binary relations between them are coded,
-- and `S` codes the successor relation.
private structure Standard (N Q W₁ W₂ S : L) (e : ℕ → L) : Prop where
  pt : ∀ v, Pt N v ↔ ∃ n, v = e n
  inj : ∀ m n, e m ≤ e n → m = n
  full : ∀ R : ℕ → ℕ → Prop, ∃ y, ∀ a b, Rel Q W₁ W₂ y (e a) (e b) ↔ R a b
  next : ∀ a b, Rel Q W₁ W₂ S (e a) (e b) ↔ b = a + 1

-- In formulas, the variables `0, 1, 2, 3, 4` stand for `N, Q, W₁, W₂, S`.
private def ptF (N v : ℕ) : Fml :=
  let y := N + v + 1
  .and (.le N v) (.and (.ex y (.not (.le y v)))
    (.all y (.imp (.le v y) (.or (.le y v) (.all (y + 1) (.le (y + 1) y))))))

private theorem holds_ptF {N v : ℕ} {x : ℕ → L} : (ptF N v).Holds x ↔ Pt (x N) (x v) := by
  simp (disch := omega) only [ptF, holds_and, holds_le, holds_ex, holds_all, holds_imp, holds_or,
    holds_not, Function.update_self, Function.update_of_ne, Pt, Coatom]

private def adjF (W u v : ℕ) : Fml :=
  let a := W + u + v + 1
  .all a (.all (a + 1) (.imp
    (.all (a + 2) (.imp (.le (a + 2) a) (.imp (.le (a + 2) (a + 1))
      (.all (a + 3) (.le (a + 2) (a + 3))))))
    (.imp (.all (a + 2) (.imp (.le a (a + 2)) (.imp (.le (a + 1) (a + 2)) (.le W (a + 2)))))
      (.or (.le a u) (.le (a + 1) v)))))

private theorem holds_adjF {W u v : ℕ} {x : ℕ → L} :
    (adjF W u v).Holds x ↔ Adj (x W) (x u) (x v) := by
  simp (disch := omega) only [adjF, holds_le, holds_all, holds_imp, holds_or,
    Function.update_self, Function.update_of_ne, Adj]

private def relF (y u v : ℕ) : Fml :=
  let q := y + u + v + 4
  .ex q (.and (ptF 1 q) (.and (.le y q) (.and (adjF 2 q u) (adjF 3 q v))))

private theorem holds_relF {y u v : ℕ} {x : ℕ → L} :
    (relF y u v).Holds x ↔ Rel (x 1) (x 2) (x 3) (x y) (x u) (x v) := by
  simp (disch := omega) only [relF, holds_and, holds_le, holds_ex, holds_ptF, holds_adjF,
    Function.update_self, Function.update_of_ne, Rel]

end Points

section Definability

-- A property of a sequence `n` of naturals and a sequence `R` of binary relations is definable when
-- one formula expresses it in all standard situations, the variable `6 + 2 * i` standing for `n i`
-- and the variable `7 + 2 * i` coding `R i`.
private def Def (P : (ℕ → ℕ) → (ℕ → ℕ → ℕ → Prop) → Prop) : Prop :=
  ∃ φ : Fml, ∀ (L : Type) [PartialOrder L] (e x : ℕ → L),
    Standard (x 0) (x 1) (x 2) (x 3) (x 4) e →
    ∀ (n : ℕ → ℕ) (R : ℕ → ℕ → ℕ → Prop), (∀ i, x (6 + 2 * i) = e (n i)) →
      (∀ i a b, Rel (x 1) (x 2) (x 3) (x (7 + 2 * i)) (e a) (e b) ↔ R i a b) →
      (φ.Holds x ↔ P n R)

variable {P P' : (ℕ → ℕ) → (ℕ → ℕ → ℕ → Prop) → Prop}

private theorem Def.congr (h : Def P) (H : ∀ n R, P n R ↔ P' n R) : Def P' := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ, fun L _ e x hs n R h1 h2 => (h L e x hs n R h1 h2).trans (H n R)⟩

private theorem Def.not (h : Def P) : Def fun n R => ¬ P n R := by
  obtain ⟨φ, h⟩ := h
  exact ⟨.not φ, fun L _ e x hs n R h1 h2 => not_congr (h L e x hs n R h1 h2)⟩

private theorem Def.or (h : Def P) (h' : Def P') : Def fun n R => P n R ∨ P' n R := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := h'
  exact ⟨.or φ ψ, fun L _ e x hs n R h1 h2 =>
    or_congr (h L e x hs n R h1 h2) (h' L e x hs n R h1 h2)⟩

private theorem Def.and (h : Def P) (h' : Def P') : Def fun n R => P n R ∧ P' n R :=
  (h.not.or h'.not).not.congr fun n R => by simp only [not_or, not_not]

private theorem Def.imp (h : Def P) (h' : Def P') : Def fun n R => P n R → P' n R :=
  (h.not.or h').congr fun _ _ => imp_iff_not_or.symm

private theorem Def.all (i : ℕ) (h : Def P) :
    Def fun n R => ∀ a, P (Function.update n i a) R := by
  obtain ⟨φ, h⟩ := h
  refine ⟨.all (6 + 2 * i) (.imp (ptF 0 (6 + 2 * i)) φ), fun L _ e x hs n R h1 h2 => ?_⟩
  simp (disch := omega) only [holds_all, holds_imp, holds_ptF, Function.update_self,
    Function.update_of_ne, hs.pt, forall_exists_index, forall_eq_apply_imp_iff]
  refine forall_congr' fun a => h L e _ ?_ _ R (fun j => ?_) (fun j c d => ?_)
  · simpa (disch := omega) only [Function.update_of_ne] using hs
  · rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hj, h1]
  · simpa (disch := omega) only [Function.update_of_ne] using h2 j c d

private theorem Def.ex (i : ℕ) (h : Def P) :
    Def fun n R => ∃ a, P (Function.update n i a) R :=
  (h.not.all i).not.congr fun n R => by simp only [not_forall, not_not]

private theorem Def.allRel (i : ℕ) (h : Def P) :
    Def fun n R => ∀ S, P n (Function.update R i S) := by
  obtain ⟨φ, h⟩ := h
  refine ⟨.all (7 + 2 * i) φ, fun L _ e x hs n R h1 h2 => ?_⟩
  have key : ∀ (y : L) (S : ℕ → ℕ → Prop), (∀ a b, Rel (x 1) (x 2) (x 3) y (e a) (e b) ↔ S a b) →
      (φ.Holds (Function.update x (7 + 2 * i) y) ↔ P n (Function.update R i S)) := by
    intro y S hy
    refine h L e _ ?_ n _ (fun j => ?_) (fun j c d => ?_)
    · simpa (disch := omega) only [Function.update_of_ne] using hs
    · rw [Function.update_of_ne (by omega), h1]
    · rcases eq_or_ne j i with rfl | hj
      · simpa (disch := omega) only [Function.update_of_ne, Function.update_self] using hy c d
      · simpa (disch := omega) only [Function.update_of_ne] using h2 j c d
  rw [holds_all]
  constructor
  · intro H S
    obtain ⟨y, hy⟩ := hs.full S
    exact (key y S hy).mp (H y)
  · exact fun H y => (key y _ fun _ _ => Iff.rfl).mpr (H _)

private theorem Def.eq (i j : ℕ) : Def fun n _ => n i = n j :=
  ⟨.le (6 + 2 * i) (6 + 2 * j), fun L _ e x hs n R h1 h2 => by
    rw [holds_le, h1, h1]
    exact ⟨hs.inj _ _, fun h => h ▸ le_rfl⟩⟩

private theorem Def.succ (i j : ℕ) : Def fun n _ => n j = n i + 1 :=
  ⟨relF 4 (6 + 2 * i) (6 + 2 * j), fun L _ e x hs n R h1 h2 => by
    rw [holds_relF, h1, h1, hs.next]⟩

private theorem Def.rel (l i j : ℕ) : Def fun n R => R l (n i) (n j) :=
  ⟨relF (7 + 2 * l) (6 + 2 * i) (6 + 2 * j), fun L _ e x hs n R h1 h2 => by
    rw [holds_relF, h1, h1, h2]⟩

private theorem Def.zero (i : ℕ) : Def fun n _ => n i = 0 :=
  ((Def.succ (i + 1) i).not.all (i + 1)).congr fun n _ => by
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    exact ⟨fun h => by_contra fun h0 => h (n i - 1) (by omega), fun h a => by omega⟩

private def Def₂ (P : ℕ → ℕ → Prop) : Prop := ∀ i j, Def fun n _ => P (n i) (n j)
private def Def₃ (P : ℕ → ℕ → ℕ → Prop) : Prop := ∀ i j k, Def fun n _ => P (n i) (n j) (n k)
private def Def₄ (P : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ i j k l, Def fun n _ => P (n i) (n j) (n k) (n l)

-- `Iter B S m y` holds when `m` steps of `S`, each knowing its number, lead from `B` to `y`.
private inductive Iter (B : ℕ → Prop) (S : ℕ → ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | zero {y} : B y → Iter B S 0 y
  | succ {u y z} : Iter B S u y → S u y z → Iter B S (u + 1) z

private theorem iter_iff {B : ℕ → Prop} {S : ℕ → ℕ → ℕ → Prop} {m y : ℕ} :
    Iter B S m y ↔ ∀ T : ℕ → ℕ → Prop, (∀ z y, z = 0 → B y → T z y) →
      (∀ u v y z, v = u + 1 → S u y z → T u y → T v z) → T m y := by
  constructor
  · intro h T h0 h1
    induction h with
    | zero hy => exact h0 _ _ rfl hy
    | succ _ hs ih => exact h1 _ _ _ _ rfl hs ih
  · intro h
    refine h _ ?_ ?_
    · rintro _ y rfl hy
      exact .zero hy
    · rintro u _ y z rfl hs hu
      exact .succ hu hs

private theorem Def₃.iter {B : ℕ → ℕ → Prop} {S : ℕ → ℕ → ℕ → ℕ → Prop} (hB : Def₂ B)
    (hS : Def₄ S) : Def₃ fun a m y => Iter (B a) (S a) m y := by
  intro i j k
  set m := i + j + k + 1
  refine (Def.allRel 0 (.imp
    (.all m (.all (m + 1) (.imp (.zero m) (.imp (hB i (m + 1)) (.rel 0 m (m + 1))))))
    (.imp (.all m (.all (m + 1) (.all (m + 2) (.all (m + 3) (.imp (.succ m (m + 1))
      (.imp (hS i m (m + 2) (m + 3)) (.imp (.rel 0 m (m + 2)) (.rel 0 (m + 1) (m + 3)))))))))
      (.rel 0 j k)))).congr fun n R => ?_
  simp (disch := omega) only [Function.update_self, Function.update_of_ne, iter_iff]

private theorem Def₃.add : Def₃ fun a b c => a + b = c := by
  refine fun i j k => (Def₃.iter (B := fun a y => y = a) (S := fun _ _ y z => z = y + 1)
    (fun i j => .eq j i) (fun _ _ k l => .succ k l) i j k).congr fun n _ => ?_
  generalize n j = b
  generalize n k = c
  constructor
  · intro h
    induction h with
    | zero h => omega
    | succ _ h ih => omega
  · intro h
    induction b generalizing c with
    | zero => exact .zero (by omega)
    | succ b ih => exact .succ (ih (n i + b) rfl) (by omega)

private theorem Def₃.mul : Def₃ fun a b c => a * b = c := by
  refine fun i j k => (Def₃.iter (B := fun _ y => y = 0) (S := fun a _ y z => y + a = z)
    (fun _ j => .zero j) (fun i _ k l => Def₃.add k i l) i j k).congr fun n _ => ?_
  generalize n j = b
  generalize n k = c
  constructor
  · intro h
    induction h with
    | zero h => simpa using h.symm
    | succ _ h ih => exact (Nat.mul_succ _ _).trans ((congrArg (· + n i) ih).trans h)
  · intro h
    induction b generalizing c with
    | zero => exact .zero (by omega)
    | succ b ih => exact .succ (ih (n i * b) rfl) (by rw [Nat.mul_succ] at h; omega)

private theorem Def₂.lt : Def₂ fun a b => a < b := by
  intro i j
  set m := i + j + 1
  refine ((((Def.succ m (m + 1)).and (Def₃.add i (m + 1) j)).ex (m + 1)).ex m).congr fun n _ => ?_
  simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  exact ⟨fun ⟨a, b, h⟩ => by omega, fun h => ⟨n j - n i - 1, n j - n i, by omega⟩⟩

private theorem Def₃.pair : Def₃ fun a b c => Nat.pair a b = c := by
  intro i j k
  set m := i + j + k + 1
  refine (((((Def₂.lt i j).and ((Def₃.mul j j m).and (Def₃.add m i k))).or
    ((Def₂.lt i j).not.and ((Def₃.mul i i m).and ((Def₃.add m i (m + 1)).and
      (Def₃.add (m + 1) j k))))).ex (m + 1)).ex m).congr fun n _ => ?_
  simp (disch := omega) only [Function.update_self, Function.update_of_ne, Nat.pair]
  split_ifs with h <;> simp [h]

private theorem def_of_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) : Def₂ fun x y => y ∈ f x := by
  induction hf with
  | zero => exact fun i j => (Def.zero j).congr fun n _ => (Part.mem_some_iff).symm
  | succ => exact fun i j => (Def.succ i j).congr fun n _ => (Part.mem_some_iff).symm
  | left =>
    refine fun i j => ((Def₃.pair j (i + j + 1) i).ex (i + j + 1)).congr fun n _ => ?_
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    exact Iff.trans ⟨fun ⟨a, h⟩ => by simp [← h], fun h =>
      ⟨_, (congrArg (Nat.pair · _) h).trans (Nat.pair_unpair (n i))⟩⟩ Part.mem_some_iff.symm
  | right =>
    refine fun i j => ((Def₃.pair (i + j + 1) j i).ex (i + j + 1)).congr fun n _ => ?_
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    exact Iff.trans ⟨fun ⟨a, h⟩ => by simp [← h], fun h =>
      ⟨_, (congrArg (Nat.pair _) h).trans (Nat.pair_unpair (n i))⟩⟩ Part.mem_some_iff.symm
  | pair _ _ hf hg =>
    intro i j
    set m := i + j + 1
    refine ((((hf i m).and ((hg i (m + 1)).and (Def₃.pair m (m + 1) j))).ex (m + 1)).ex m).congr
      fun n _ => ?_
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    simp [Seq.seq]
  | comp _ _ hf hg =>
    intro i j
    set m := i + j + 1
    refine (((hg i m).and (hf m j)).ex m).congr fun n _ => ?_
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    exact Part.mem_bind_iff.symm
  | @prec f g _ _ hf hg =>
    have hs : Def₄ fun a u y z => z ∈ g (Nat.pair a (Nat.pair u y)) := by
      intro i j k l
      set m := i + j + k + l + 1
      refine ((((Def₃.pair j k m).and ((Def₃.pair i m (m + 1)).and (hg (m + 1) l))).ex
        (m + 1)).ex m).congr fun n _ => ?_
      simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      simp
    intro i j
    set m := i + j + 1
    refine ((((Def₃.pair m (m + 1) i).and (Def₃.iter hf hs m (m + 1) j)).ex (m + 1)).ex m).congr
      fun n _ => ?_
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    have key : ∀ a k y, Iter (fun y => y ∈ f a) (fun u y z => z ∈ g (Nat.pair a (Nat.pair u y)))
        k y ↔ y ∈ (Nat.rec (f a) (fun y IH => do let i ← IH; g (Nat.pair a (Nat.pair y i))) k :
          Part ℕ) := by
      intro a k
      induction k with
      | zero => exact fun y => ⟨fun h => by cases h; assumption, .zero⟩
      | succ k ih =>
        intro y
        simp only [Part.bind_eq_bind, Part.mem_bind_iff]
        constructor
        · rintro (_ | ⟨h, h'⟩)
          exact ⟨_, (ih _).mp h, h'⟩
        · rintro ⟨u, h, h'⟩
          exact .succ ((ih _).mpr h) h'
    simp only [key]
    constructor
    · rintro ⟨a, k, h, h'⟩
      simpa only [Nat.unpaired, ← h, Nat.unpair_pair] using h'
    · exact fun h => ⟨_, _, Nat.pair_unpair (n i), h⟩
  | @rfind f _ hf =>
    have hs : Def₃ fun a u y => y ∈ f (Nat.pair a u) := by
      intro i j k
      set m := i + j + k + 1
      refine (((Def₃.pair i j m).and (hf m k)).ex m).congr fun n _ => ?_
      simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      simp
    intro i j
    set m := i + j + 1
    refine (((((Def.zero m).and (hs i j m)).ex m).and
      (((Def₂.lt m j).imp (((Def.zero (m + 1)).not.and (hs i m (m + 1))).ex (m + 1))).all m))).congr
      fun n _ => ?_
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    refine Iff.trans (and_congr ?_ (forall₂_congr fun a _ => ?_)) Nat.mem_rfind.symm
    · exact Iff.trans (by simp) (Part.mem_map_iff _).symm
    · exact Iff.trans (by simp only [decide_eq_false_iff_not, and_comm]) (Part.mem_map_iff _).symm

end Definability

/-! ### A finite list of conditions with only standard models -/

section Rules
variable {L : Type} [PartialOrder L]

-- Every point of `N` has an element below all other points but not below it.
private def Isolated (N : L) : Prop :=
  ∀ v, Pt N v → ∃ w, ¬ w ≤ v ∧ ∀ u, Pt N u → ¬ u ≤ v → w ≤ u

-- Every point of `Q` is joined to at most one point of `N` inside `W`.
private def Functional (N Q W : L) : Prop :=
  ∀ q, Pt Q q → ∀ a, Pt N a → ∀ b, Pt N b → Adj W q a → Adj W q b → a ≤ b

-- The conditions on `N, Q, W₁, W₂, S` say that the points of `N`, with the relation coded by `S`,
-- are the naturals with their successor function, and that the points of `Q` represent all pairs of
-- points of `N`. The condition on `F` says that the points of `N` separate the elements above `F`.
private structure Rules (N Q W₁ W₂ S F : L) : Prop where
  isolated : Isolated N
  isolatedPairs : Isolated Q
  fst : Functional N Q W₁
  snd : Functional N Q W₂
  pair : ∀ a, Pt N a → ∀ b, Pt N b → ∃ q, Pt Q q ∧ Adj W₁ q a ∧ Adj W₂ q b
  zero : ∃ z, Pt N z ∧ (∀ a, Pt N a → ¬ Rel Q W₁ W₂ S a z) ∧
    ∀ y, y ≤ z → (∀ a, Pt N a → ∀ b, Pt N b → Rel Q W₁ W₂ S a b → y ≤ a → y ≤ b) →
      ∀ a, Pt N a → y ≤ a
  next : ∀ a, Pt N a → ∃ b, Pt N b ∧ Rel Q W₁ W₂ S a b
  func : ∀ a, Pt N a → ∀ b, Pt N b → ∀ c, Pt N c → Rel Q W₁ W₂ S a b → Rel Q W₁ W₂ S a c → b ≤ c
  inj : ∀ a, Pt N a → ∀ b, Pt N b → ∀ c, Pt N c → Rel Q W₁ W₂ S a c → Rel Q W₁ W₂ S b c → a ≤ b
  sep : ∀ y, F ≤ y → ∀ z, ¬ z ≤ y → ∃ v, Pt N v ∧ y ≤ v ∧ ¬ z ≤ v

private theorem Pt.eq {N u v : L} (hu : Pt N u) (hv : Pt N v) (h : u ≤ v) : u = v := by
  obtain ⟨y, hy⟩ := hv.2.1
  exact h.antisymm ((hu.2.2 v h).resolve_right fun H => hy (H y))

-- The infimum of a set of isolated points is below no other point.
private theorem Isolated.exists_inf {N : L} (hN : Isolated N) (hL : ∀ s : Set L, ∃ y, IsGLB s y)
    (s : Set L) (hs : ∀ v ∈ s, Pt N v) :
    ∃ y, (∀ v, Pt N v → (y ≤ v ↔ v ∈ s)) ∧ ∀ z, (∀ v ∈ s, z ≤ v) → z ≤ y := by
  obtain ⟨y, hy⟩ := hL s
  refine ⟨y, fun v hv => ⟨fun h => by_contra fun hvs => ?_, fun h => hy.1 h⟩, fun z hz => hy.2 hz⟩
  obtain ⟨w, hw, hw'⟩ := hN v hv
  exact hw ((hy.2 fun u hu => hw' u (hs u hu) fun h' => hvs ((hs u hu).eq hv h' ▸ hu)).trans h)

private theorem Rules.exists_standard {N Q W₁ W₂ S F : L} (h : Rules N Q W₁ W₂ S F)
    (hL : ∀ s : Set L, ∃ y, IsGLB s y) : ∃ e, Standard N Q W₁ W₂ S e := by
  obtain ⟨z, hz, hz0, hind⟩ := h.zero
  choose! f hf hf' using h.next
  set e : ℕ → L := fun n => f^[n] z
  have hsucc : ∀ n, e (n + 1) = f (e n) := fun n => Function.iterate_succ_apply' f n z
  have hpt : ∀ n, Pt N (e n) := fun n => by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [hsucc]
      exact hf _ ih
  have hnext : ∀ n, Rel Q W₁ W₂ S (e n) (e (n + 1)) := fun n => by
    rw [hsucc]
    exact hf' _ (hpt n)
  have hinj : ∀ m n, e m ≤ e n → m = n := by
    intro m
    induction m with
    | zero =>
      rintro (_ | n) hmn
      · rfl
      · exact (hz0 _ (hpt n) ((hpt 0).eq (hpt _) hmn ▸ hnext n :)).elim
    | succ m ih =>
      rintro (_ | n) hmn
      · exact (hz0 _ (hpt m) ((hpt _).eq (hpt 0) hmn ▸ hnext m :)).elim
      · rw [ih n (h.inj _ (hpt m) _ (hpt n) _ (hpt (n + 1))
          ((hpt (m + 1)).eq (hpt (n + 1)) hmn ▸ hnext m) (hnext n))]
  have hsurj : ∀ v, Pt N v → ∃ n, v = e n := by
    obtain ⟨y, hy, -⟩ := h.isolated.exists_inf hL (Set.range e) (Set.forall_mem_range.mpr hpt)
    intro v hv
    obtain ⟨n, hn⟩ := (hy v hv).mp (hind y ((hy z hz).mpr ⟨0, rfl⟩) (fun a ha b hb hab hya => by
      obtain ⟨n, rfl⟩ := (hy a ha).mp hya
      exact (hy b hb).mpr ⟨n + 1, (hpt _).eq hb (h.func _ ha _ (hpt _) _ hb (hnext n) hab)⟩) v hv)
    exact ⟨n, hn.symm⟩
  refine ⟨e, fun v => ⟨hsurj v, fun ⟨n, hn⟩ => hn ▸ hpt n⟩, hinj, fun R => ?_, fun a b =>
    ⟨fun hab => hinj _ _ (h.func _ (hpt a) _ (hpt b) _ (hpt _) hab (hnext a)),
      fun hab => hab ▸ hnext a⟩⟩
  obtain ⟨y, hy, -⟩ := h.isolatedPairs.exists_inf hL
    {q | Pt Q q ∧ ∃ a b, R a b ∧ Adj W₁ q (e a) ∧ Adj W₂ q (e b)} fun v hv => hv.1
  refine ⟨y, fun a b => ⟨?_, fun hab => ?_⟩⟩
  · rintro ⟨q, hq, hyq, ha, hb⟩
    obtain ⟨-, a', b', hab, ha', hb'⟩ := (hy q hq).mp hyq
    rwa [hinj _ _ (h.fst q hq _ (hpt a) _ (hpt a') ha ha'),
      hinj _ _ (h.snd q hq _ (hpt b) _ (hpt b') hb hb')]
  · obtain ⟨q, hq, ha, hb⟩ := h.pair _ (hpt a) _ (hpt b)
    exact ⟨q, hq, (hy q hq).mpr ⟨hq, a, b, hab, ha, hb⟩, ha, hb⟩

-- There is a chain with `m` strict steps above `F`.
private def Chain (m : ℕ) (F : L) : Prop :=
  ∃ y : ℕ → L, F ≤ y 0 ∧ ∀ i < m, y i ≤ y (i + 1) ∧ ¬ y (i + 1) ≤ y i

-- When the points above `F` are the first `b` naturals, the longest chain above `F` has `b` steps.
private theorem Rules.chain_iff {N Q W₁ W₂ S F : L} {e : ℕ → L} (h : Rules N Q W₁ W₂ S F)
    (hL : ∀ s : Set L, ∃ y, IsGLB s y) (he : Standard N Q W₁ W₂ S e) {b : ℕ}
    (hF : ∀ a, F ≤ e a ↔ a < b) (m : ℕ) : Chain m F ↔ m ≤ b := by
  have hpt : ∀ n, Pt N (e n) := fun n => (he.pt _).mpr ⟨n, rfl⟩
  constructor
  · rintro ⟨y, hy0, hy⟩
    have hmono : ∀ j ≤ m, ∀ i ≤ j, y i ≤ y j := by
      intro j hj
      induction j with
      | zero =>
        intro i hi
        rw [Nat.le_zero.mp hi]
      | succ j ih =>
        intro i hi
        rcases Nat.le_succ_iff.mp hi with hi | rfl
        · exact (ih (by omega) i hi).trans (hy j (by omega)).1
        · exact le_rfl
    have hFy : ∀ i < m, F ≤ y i := fun i hi => hy0.trans (hmono i hi.le 0 (Nat.zero_le _))
    have H : ∀ i < m, ∃ a, y i ≤ e a ∧ ¬ y (i + 1) ≤ e a := fun i hi => by
      obtain ⟨v, hv, h1, h2⟩ := h.sep (y i) (hFy i hi) _ (hy i hi).2
      obtain ⟨a, rfl⟩ := (he.pt v).mp hv
      exact ⟨a, h1, h2⟩
    choose! a ha ha' using H
    have hne : ∀ i j, i < j → j < m → a i ≠ a j := fun i j hij hj hne =>
      ha' i (hij.trans hj) (hne ▸ (hmono j hj.le (i + 1) hij).trans (ha j hj))
    have := Finset.card_le_card_of_injOn (s := Finset.range m) (t := Finset.range b) a
      (fun i hi => Finset.mem_coe.mpr (Finset.mem_range.mpr ((hF _).mp
        ((hFy i (Finset.mem_range.mp hi)).trans (ha i (Finset.mem_range.mp hi))))))
      (fun i hi j hj hij => by
        rcases lt_trichotomy i j with hlt | rfl | hlt
        · exact (hne i j hlt (Finset.mem_range.mp hj) hij).elim
        · rfl
        · exact (hne j i hlt (Finset.mem_range.mp hi) hij.symm).elim)
    simpa using this
  · intro hm
    have H : ∀ i : ℕ, ∃ y, (∀ j, y ≤ e j ↔ i ≤ j ∧ j < b) ∧
        ∀ z, (∀ j, i ≤ j → j < b → z ≤ e j) → z ≤ y := fun i => by
      obtain ⟨y, hy, hy'⟩ := h.isolated.exists_inf hL (e '' {j | i ≤ j ∧ j < b})
        (Set.forall_mem_image.mpr fun n _ => hpt n)
      refine ⟨y, fun j => (hy _ (hpt j)).trans ⟨?_, fun hj => ⟨j, hj, rfl⟩⟩, fun z hz =>
        hy' z (Set.forall_mem_image.mpr fun n hn => hz n hn.1 hn.2)⟩
      rintro ⟨n, hn, hnj⟩
      exact he.inj _ _ hnj.le ▸ hn
    choose y hy hy' using H
    refine ⟨y, hy' 0 F fun j _ hj => (hF j).mpr hj, fun i hi => ⟨hy' (i + 1) _ fun j hj hjb =>
      (hy i j).mpr ⟨by omega, hjb⟩, fun hle => ?_⟩⟩
    have := (hy (i + 1) i).mp (hle.trans ((hy i i).mpr ⟨le_rfl, by omega⟩))
    omega

private def Fml.allPt (N i : ℕ) (φ : Fml) : Fml := .all i (.imp (ptF N i) φ)
private def Fml.exPt (N i : ℕ) (φ : Fml) : Fml := .ex i (.and (ptF N i) φ)

-- The conditions as one formula, in the variables `0, …, 5`.
private def rulesF : Fml :=
  let isolated N := .allPt N 6 (.ex 7 (.and (.not (.le 7 6))
    (.allPt N 8 (.imp (.not (.le 8 6)) (.le 7 8)))))
  let functional W := .allPt 1 6 (.allPt 0 7 (.allPt 0 8
    (.imp (adjF W 6 7) (.imp (adjF W 6 8) (.le 7 8)))))
  .and (isolated 0) <| .and (isolated 1) <| .and (functional 2) <| .and (functional 3) <|
  .and (.allPt 0 6 (.allPt 0 7 (.exPt 1 8 (.and (adjF 2 8 6) (adjF 3 8 7))))) <|
  .and (.exPt 0 6 (.and (.allPt 0 7 (.not (relF 4 7 6)))
    (.all 7 (.imp (.le 7 6) (.imp
      (.allPt 0 8 (.allPt 0 9 (.imp (relF 4 8 9) (.imp (.le 7 8) (.le 7 9)))))
      (.allPt 0 8 (.le 7 8))))))) <|
  .and (.allPt 0 6 (.exPt 0 7 (relF 4 6 7))) <|
  .and (.allPt 0 6 (.allPt 0 7 (.allPt 0 8 (.imp (relF 4 6 7) (.imp (relF 4 6 8) (.le 7 8)))))) <|
  .and (.allPt 0 6 (.allPt 0 7 (.allPt 0 8 (.imp (relF 4 6 8) (.imp (relF 4 7 8) (.le 6 7)))))) <|
  .all 6 (.imp (.le 5 6) (.all 7 (.imp (.not (.le 7 6))
    (.exPt 0 8 (.and (.le 6 8) (.not (.le 7 8)))))))

private theorem holds_rulesF {x : ℕ → L} :
    rulesF.Holds x ↔ Rules (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have : ∀ N Q W₁ W₂ S F : L, Rules N Q W₁ W₂ S F ↔ _ := fun N Q W₁ W₂ S F =>
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => And.intro a <| And.intro b <| And.intro c <|
      And.intro d <| And.intro e <| And.intro f <| And.intro g <| And.intro h <| And.intro i j,
    fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩
  rw [this]
  simp (disch := decide) only [rulesF, Fml.allPt, Fml.exPt, holds_and, holds_le, holds_ex,
    holds_all, holds_imp, holds_not, holds_ptF, holds_adjF, holds_relF, Function.update_self,
    Function.update_of_ne, Isolated, Functional]

end Rules

/-! ### The lattice-ordered group of a graph -/

section Graph
variable {V E : Type} {s t : E → V}

private theorem support_op {f g : V → ℝ} (op : ℝ → ℝ → ℝ) (h : op 0 0 = 0) :
    (Function.support fun v => op (f v) (g v)) ⊆ Function.support f ∪ Function.support g := by
  intro v hv
  by_contra hc
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
  exact hv (by simp only [hc.1, hc.2, h])

-- Real functions on the vertices `V` and on one copy of `ℝ` for each edge, continuous on each copy.
-- The points `0` and `1` of the copy of `e` are identified with the ends `s e` and `t e`, and only
-- finitely many vertices have a nonzero value.
private def graphFun (s t : E → V) : AddSubgroup (V ⊕ E × ℝ → ℝ) where
  carrier := {f | (Function.support fun v => f (.inl v)).Finite ∧ ∀ e,
    Continuous (fun r => f (.inr (e, r))) ∧ f (.inr (e, 0)) = f (.inl (s e)) ∧
      f (.inr (e, 1)) = f (.inl (t e))}
  zero_mem' := ⟨by simp, fun e => ⟨continuous_const, rfl, rfl⟩⟩
  add_mem' := fun hf hg => ⟨(hf.1.union hg.1).subset (support_op (· + ·) (add_zero 0)),
    fun e => ⟨(hf.2 e).1.add (hg.2 e).1, congrArg₂ (· + ·) (hf.2 e).2.1 (hg.2 e).2.1,
      congrArg₂ (· + ·) (hf.2 e).2.2 (hg.2 e).2.2⟩⟩
  neg_mem' := fun {f} hf => ⟨by simpa using hf.1,
    fun e => ⟨(hf.2 e).1.neg, congrArg Neg.neg (hf.2 e).2.1, congrArg Neg.neg (hf.2 e).2.2⟩⟩

private instance instLatticeGraphFun : Lattice (graphFun s t) :=
  Subtype.lattice
    (fun _ _ hf hg => ⟨(hf.1.union hg.1).subset (support_op max (max_self 0)),
      fun e => ⟨(hf.2 e).1.max (hg.2 e).1, congrArg₂ max (hf.2 e).2.1 (hg.2 e).2.1,
        congrArg₂ max (hf.2 e).2.2 (hg.2 e).2.2⟩⟩)
    (fun _ _ hf hg => ⟨(hf.1.union hg.1).subset (support_op min (min_self 0)),
      fun e => ⟨(hf.2 e).1.min (hg.2 e).1, congrArg₂ min (hf.2 e).2.1 (hg.2 e).2.1,
        congrArg₂ min (hf.2 e).2.2 (hg.2 e).2.2⟩⟩)

private abbrev GraphGroup (s t : E → V) := Multiplicative (graphFun s t)

private instance instLatticeGraphGroup : Lattice (GraphGroup s t) :=
  inferInstanceAs (Lattice (graphFun s t))

private def ev (f : GraphGroup s t) (x : V ⊕ E × ℝ) : ℝ := (Multiplicative.toAdd f).1 x

section Evaluation
variable (f g : GraphGroup s t) (x : V ⊕ E × ℝ)

private theorem ev_mul : ev (f * g) x = ev f x + ev g x := rfl

private theorem ev_one : ev (1 : GraphGroup s t) x = 0 := rfl

private theorem ev_inv : ev f⁻¹ x = -ev f x := rfl

private theorem ev_div : ev (f / g) x = ev f x - ev g x := rfl

private theorem ev_sup : ev (f ⊔ g) x = max (ev f x) (ev g x) := rfl

private theorem ev_mabs : ev (mabs f) x = |ev f x| := rfl

private theorem ev_pow (n : ℕ) : ev (f ^ n) x = n * ev f x := by
  induction n with
  | zero => simp [ev_one]
  | succ n ih =>
    rw [pow_succ, ev_mul, ih]
    push_cast
    ring

end Evaluation

private theorem ev_le {f g : GraphGroup s t} : f ≤ g ↔ ∀ x, ev f x ≤ ev g x := Iff.rfl

private theorem ev_injective : Function.Injective (ev : GraphGroup s t → _) :=
  fun _ _ h => Multiplicative.toAdd.injective (Subtype.ext h)

private instance instIsOrderedMonoidGraphGroup : IsOrderedMonoid (GraphGroup s t) where
  mul_le_mul_left f g h k := ev_le.mpr fun x => by
    rw [ev_mul, ev_mul]
    exact add_le_add_left (ev_le.mp h x) _

private abbrev LIdeal (G : Type) [CommGroup G] [Lattice G] := {H : Subgroup G // IsLIdeal H}

private theorem LIdeal.not_le {G : Type} [CommGroup G] [Lattice G] {H K : LIdeal G} :
    ¬ K ≤ H ↔ ∃ g ∈ K.1, g ∉ H.1 := IsConcreteLE.not_le_iff_exists (p := K.1)

-- The `l`-ideal of the functions vanishing on a set of points.
private def van (s t : E → V) (Z : Set (V ⊕ E × ℝ)) : LIdeal (GraphGroup s t) :=
  ⟨{ carrier := {f | ∀ x ∈ Z, ev f x = 0}
     one_mem' := fun x _ => ev_one x
     mul_mem' := fun {f g} hf hg x hx => by rw [ev_mul, hf x hx, hg x hx, add_zero]
     inv_mem' := fun {f} hf x hx => by rw [ev_inv, hf x hx, neg_zero] },
   fun a ha b hb x hx => abs_nonpos_iff.mp (by
    have := ev_le.mp hb x
    rwa [ev_mabs, ev_mabs, show ev a x = 0 from ha x hx, abs_zero] at this)⟩

private theorem van_anti {Z Z' : Set (V ⊕ E × ℝ)} (h : Z ⊆ Z') : van s t Z' ≤ van s t Z :=
  fun _ hf x hx => hf x (h hx)

-- The `l`-ideal of the functions vanishing at the vertices in `P`.
private def vert (s t : E → V) (P : Set V) : LIdeal (GraphGroup s t) := van s t (Sum.inl '' P)

private theorem mem_vert {P : Set V} {f : GraphGroup s t} :
    f ∈ (vert s t P).1 ↔ ∀ v ∈ P, ev f (.inl v) = 0 := Set.forall_mem_image

open Classical in
-- A function with value `1` at the vertex `v` that vanishes at the other vertices and, on each
-- edge, on the half away from `v`.
private noncomputable def bump (s t : E → V) (v : V) : GraphGroup s t :=
  Multiplicative.ofAdd ⟨fun x => match x with
    | .inl u => if u = v then 1 else 0
    | .inr (e, r) => (if s e = v then max 0 (1 - 2 * r) else 0) +
        if t e = v then max 0 (2 * r - 1) else 0,
    (Set.finite_singleton v).subset fun _ hu => by_contra fun h => hu (ite_eq_right h),
    fun e => ⟨by dsimp only; split_ifs <;> fun_prop, by dsimp only; norm_num,
      by dsimp only; norm_num⟩⟩

open Classical in
private theorem ev_bump_inl {u v : V} : ev (bump s t v) (.inl u) = if u = v then 1 else 0 := rfl

open Classical in
private theorem ev_bump_inr {e : E} {r : ℝ} {v : V} : ev (bump s t v) (.inr (e, r)) =
    (if s e = v then max 0 (1 - 2 * r) else 0) + if t e = v then max 0 (2 * r - 1) else 0 := rfl

private theorem bump_notMem {v : V} : bump s t v ∉ (vert s t {v}).1 := fun h => by
  have := mem_vert.mp h v rfl
  simp [ev_bump_inl] at this

private theorem vert_le {P : Set V} {v : V} : vert s t P ≤ vert s t {v} ↔ v ∈ P := by
  refine ⟨fun h => by_contra fun hv => bump_notMem (@h (bump s t v) (mem_vert.mpr fun u hu => ?_)),
    fun h => van_anti (by simpa using h)⟩
  rw [ev_bump_inl, ite_eq_right]
  rintro rfl
  exact hv hu

private theorem mem_of_vanishing {H : LIdeal (GraphGroup s t)} {P : Set V} (hP : vert s t P ≤ H)
    (T : Finset V) : ∀ g : GraphGroup s t, 1 ≤ g → (∀ v ∈ P, ev g (.inl v) ≠ 0 → v ∈ T) →
      (∀ v ∈ P, v ∈ T → ∃ h ∈ H.1, ev h (.inl v) ≠ 0) → g ∈ H.1 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact fun g _ hg _ => hP (mem_vert.mpr fun v hv => by_contra fun h => by simpa using hg v hv h)
  | insert v T _ ih =>
    intro g hg0 hg hT
    by_cases hv : v ∈ P
    · obtain ⟨h, hh, hhv⟩ := hT v hv (Finset.mem_insert_self v T)
      obtain ⟨n, hn⟩ := exists_nat_ge (ev g (.inl v) / |ev h (.inl v)|)
      rw [div_le_iff₀ (abs_pos.mpr hhv)] at hn
      have hev : ∀ x, ev (g / mabs h ^ n ⊔ 1) x = max (ev g x - n * |ev h x|) 0 := fun x => by
        rw [ev_sup, ev_div, ev_pow, ev_mabs, ev_one]
      have key : g / mabs h ^ n ⊔ 1 ∈ H.1 := by
        refine ih _ le_sup_right (fun u hu hgu => ?_)
          fun u hu huT => hT u hu (Finset.mem_insert_of_mem huT)
        rw [hev] at hgu
        refine (Finset.mem_insert.mp (hg u hu fun h0 => hgu ?_)).resolve_left ?_
        · rw [h0, zero_sub, max_eq_right (neg_nonpos.mpr (by positivity))]
        · rintro rfl
          exact hgu (max_eq_right (by linarith))
      refine H.2 _ (H.1.mul_mem key (H.1.pow_mem (H.2 h hh _ (by rw [mabs_mabs])) n)) g
        (ev_le.mpr fun x => ?_)
      have h0 : 0 ≤ ev g x := ev_le.mp hg0 x
      rw [ev_mabs, ev_mabs, ev_mul, hev, ev_pow, ev_mabs, abs_of_nonneg h0]
      exact le_trans (by linarith [le_max_left (ev g x - n * |ev h x|) 0]) (le_abs_self _)
    · exact ih g hg0 (fun u hu h => (Finset.mem_insert.mp (hg u hu h)).resolve_left
        fun h => hv (h ▸ hu)) fun u hu huT => hT u hu (Finset.mem_insert_of_mem huT)

-- Above `vert P`, two `l`-ideals are told apart by a vertex in `P`.
private theorem vert_sep {H K : LIdeal (GraphGroup s t)} {P : Set V} (hP : vert s t P ≤ H)
    (hK : ¬ K ≤ H) : ∃ v ∈ P, H ≤ vert s t {v} ∧ ¬ K ≤ vert s t {v} := by
  obtain ⟨g, hgK, hgH⟩ := LIdeal.not_le.mp hK
  by_contra! hc
  refine hgH (H.2 _ (mem_of_vanishing hP (Multiplicative.toAdd g).2.1.toFinset (mabs g)
    (ev_le.mpr fun x => abs_nonneg _) ?_ ?_) g (by rw [mabs_mabs]))
  · intro v _ hv
    rw [ev_mabs, abs_ne_zero] at hv
    exact (Set.Finite.mem_toFinset _).mpr hv
  · intro v hv hvT
    by_contra! hc'
    exact (Set.Finite.mem_toFinset _).mp hvT (mem_vert.mp (hc v hv (fun h hh => mem_vert.mpr
      fun u hu => by rw [Set.mem_singleton_iff.mp hu]; exact hc' h hh) hgK) v rfl)

private theorem pt_vert {P : Set V} {x : LIdeal (GraphGroup s t)} :
    Pt (vert s t P) x ↔ ∃ v ∈ P, x = vert s t {v} := by
  have hc : ∀ v, Coatom (vert s t {v}) := fun v => by
    refine ⟨⟨vert s t ∅, fun h => (vert_le.mp h).elim⟩,
      fun y hy => or_iff_not_imp_left.mpr fun h z => ?_⟩
    by_contra hz
    obtain ⟨u, rfl, h', -⟩ := vert_sep hy hz
    exact h h'
  constructor
  · rintro ⟨h1, ⟨y, hy⟩, h2⟩
    obtain ⟨v, hv, h, -⟩ := vert_sep h1 hy
    obtain ⟨z, hz⟩ := (hc v).1
    exact ⟨v, hv, h.antisymm ((h2 _ h).resolve_right fun H => hz (H z))⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨vert_le.mpr hv, hc v⟩

private theorem isolated_vert {P : Set V} : Isolated (vert s t P) := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := pt_vert.mp hx
  refine ⟨vert s t (P \ {v}), fun h => (vert_le.mp h).2 rfl, fun u hu huv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := pt_vert.mp hu
  exact vert_le.mpr ⟨hw, fun h => huv (by rw [Set.mem_singleton_iff.mp h])⟩

-- The `l`-ideal of the functions vanishing at all vertices and on the edges outside `C`.
private def edges (s t : E → V) (C : Set E) : LIdeal (GraphGroup s t) :=
  van s t {x | ∀ e r, x = .inr (e, r) → e ∉ C}

private theorem mem_edges {C : Set E} {f : GraphGroup s t} : f ∈ (edges s t C).1 ↔
    (∀ v, ev f (.inl v) = 0) ∧ ∀ e ∉ C, ∀ r, ev f (.inr (e, r)) = 0 := by
  refine ⟨fun h => ⟨fun v => h _ (by simp), fun e he r => h _ (by simpa using he)⟩, ?_⟩
  rintro ⟨h1, h2⟩ (v | ⟨e, r⟩) hx
  · exact h1 v
  · exact h2 e (hx e r rfl) r

open Classical in
-- The restriction to the edges in `K` of a function vanishing at all vertices.
private noncomputable def cut (K : Set E) (f : GraphGroup s t) (hf : ∀ v, ev f (.inl v) = 0) :
    GraphGroup s t :=
  Multiplicative.ofAdd ⟨fun x => match x with
    | .inl _ => 0
    | .inr (e, r) => if e ∈ K then ev f (.inr (e, r)) else 0,
    by simp, fun e => by
      have h := (Multiplicative.toAdd f).2.2 e
      dsimp only
      split_ifs
      · exact ⟨h.1, h.2.1.trans (hf _), h.2.2.trans (hf _)⟩
      · exact ⟨continuous_const, rfl, rfl⟩⟩

open Classical in
private theorem ev_cut_inr {K : Set E} {f : GraphGroup s t} (hf : ∀ v, ev f (.inl v) = 0) (e : E)
    (r : ℝ) : ev (cut K f hf) (.inr (e, r)) = if e ∈ K then ev f (.inr (e, r)) else 0 := rfl

open Classical in
-- A function that is nonzero exactly on the edge `e₀` without its ends.
private noncomputable def arc (s t : E → V) (e₀ : E) : GraphGroup s t :=
  Multiplicative.ofAdd ⟨fun x => match x with
    | .inl _ => 0
    | .inr (e, r) => if e = e₀ then r * (1 - r) else 0,
    by simp, fun e => ⟨by dsimp only; split_ifs <;> fun_prop, by simp, by simp⟩⟩

private theorem adj_of_edge {C : Set E} {e : E} (he : e ∈ C) :
    Adj (edges s t C) (vert s t {s e}) (vert s t {t e}) := by
  intro a b hab hcov
  by_contra! hc
  obtain ⟨⟨f, hfa, hf⟩, ⟨g, hgb, hg⟩⟩ := hc.imp LIdeal.not_le.mp LIdeal.not_le.mp
  rw [mem_vert] at hf hg
  simp only [Set.mem_singleton_iff, forall_eq] at hf hg
  have hopen : ∀ c : LIdeal (GraphGroup s t), IsOpen {r | ∃ h ∈ c.1, ev h (.inr (e, r)) ≠ 0} :=
    fun c => by
      have : {r | ∃ h ∈ c.1, ev h (.inr (e, r)) ≠ 0} =
          ⋃ h ∈ c.1, {r | ev h (.inr (e, r)) ≠ 0} := by
        ext r
        simp
      rw [this]
      exact isOpen_biUnion fun h _ =>
        isOpen_ne_fun ((Multiplicative.toAdd h).2.2 e).1 continuous_const
  have h0 : ∀ h : GraphGroup s t, ev h (.inr (e, 0)) = ev h (.inl (s e)) :=
    fun h => ((Multiplicative.toAdd h).2.2 e).2.1
  have h1 : ∀ h : GraphGroup s t, ev h (.inr (e, 1)) = ev h (.inl (t e)) :=
    fun h => ((Multiplicative.toAdd h).2.2 e).2.2
  obtain ⟨r, -, ⟨h, hh, hr⟩, ⟨k, hk, hr'⟩⟩ := isPreconnected_univ _ _ (hopen a) (hopen b)
    (fun r _ => by
      by_contra hr
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at hr
      have := hcov (van s t {.inr (e, r)}) (fun h hh x hx => hx ▸ hr.1 h hh)
        (fun h hh x hx => hx ▸ hr.2 h hh)
        (mem_edges.mpr ⟨fun _ => rfl, fun e' he' r => ite_eq_right fun h : e' = e => he' (h ▸ he)⟩ :
          arc s t e ∈ (edges s t C).1) _ rfl
      rcases mul_eq_zero.mp ((ite_eq_left rfl).symm.trans this) with h | h
      · exact hf ((h0 f).symm.trans (h ▸ hr.1 f hfa))
      · exact hg ((h1 g).symm.trans ((sub_eq_zero.mp h) ▸ hr.2 g hgb)))
    ⟨0, trivial, f, hfa, by rwa [h0]⟩ ⟨1, trivial, g, hgb, by rwa [h1]⟩
  have hinf : ∀ x, 0 ≤ ev (mabs h ⊓ mabs k) x := fun x => le_min (abs_nonneg _) (abs_nonneg _)
  have := hab ⟨a.1 ⊓ b.1, fun x hx y hy => ⟨a.2 x hx.1 y hy, b.2 x hx.2 y hy⟩⟩
    (fun _ h => h.1) (fun _ h => h.2) (van s t Set.univ)
    (⟨a.2 h hh _ (ev_le.mpr fun x => (abs_of_nonneg (hinf x)).trans_le (min_le_left _ _)),
      b.2 k hk _ (ev_le.mpr fun x => (abs_of_nonneg (hinf x)).trans_le (min_le_right _ _))⟩ :
      mabs h ⊓ mabs k ∈ a.1 ⊓ b.1) (.inr (e, r)) trivial
  exact (lt_min (abs_pos.mpr hr) (abs_pos.mpr hr')).ne' this

private theorem adj_iff {C : Set E} {u v : V} (huv : u ≠ v) (hu : ∀ e, t e ≠ u) :
    Adj (edges s t C) (vert s t {u}) (vert s t {v}) ↔ ∃ e ∈ C, s e = u ∧ t e = v := by
  classical
  refine ⟨fun h => ?_, fun ⟨e, he, h1, h2⟩ => h1 ▸ h2 ▸ adj_of_edge he⟩
  by_contra! hc
  -- The star of `u`: its edges in `C` whole, and the half near `u` of its other edges.
  set U : Set (V ⊕ E × ℝ) := {x | x = .inl u ∨ ∃ e r, x = .inr (e, r) ∧ s e = u ∧
    (e ∈ C ∨ r < 1 / 2)}
  rcases h (van s t Uᶜ) (van s t U)
    (fun z h1 h2 w f hf => by
      have : f = 1 := ev_injective (funext fun x => by
        by_cases hx : x ∈ U
        · exact h2 hf x hx
        · exact h1 hf x hx)
      rw [this]
      exact w.1.one_mem)
    (fun z h1 h2 f hf => by
      obtain ⟨hf1, hf2⟩ := mem_edges.mp hf
      have : f = cut {e | s e = u} f hf1 * cut {e | s e ≠ u} f hf1 := by
        refine ev_injective (funext ?_)
        rintro (w | ⟨e, r⟩)
        · exact (hf1 w).trans (add_zero 0).symm
        · rw [ev_mul, ev_cut_inr, ev_cut_inr]
          by_cases h : s e = u <;> simp [h]
      rw [this]
      refine z.1.mul_mem (h1 ?_) (h2 ?_)
      · rintro (w | ⟨e, r⟩) hx
        · rfl
        · rw [ev_cut_inr]
          split_ifs with h
          · exact hf2 e (fun he => hx (.inr ⟨e, r, rfl, h, .inl he⟩)) r
          · rfl
      · rintro _ (rfl | ⟨e, r, rfl, h, -⟩)
        · rfl
        · exact ite_eq_right (not_not.mpr h)) with h | h
  · refine bump_notMem (h (show bump s t u ∈ (van s t Uᶜ).1 from ?_))
    rintro (w | ⟨e, r⟩) hx
    · exact ite_eq_right fun h : w = u => hx (.inl (h ▸ rfl))
    · rw [ev_bump_inr, ite_eq_right (hu e), add_zero]
      split_ifs with h
      · have : ¬ r < 1 / 2 := fun hr => hx (.inr ⟨e, r, rfl, h, .inr hr⟩)
        exact max_eq_left (by linarith)
      · rfl
  · refine bump_notMem (h (show bump s t v ∈ (van s t U).1 from ?_))
    rintro _ (rfl | ⟨e, r, rfl, h, h'⟩)
    · exact ite_eq_right huv
    · rw [ev_bump_inr, ite_eq_right (h ▸ huv), zero_add]
      split_ifs with h''
      · have := h'.resolve_left fun he => hc e he h h''
        exact max_eq_left (by linarith)
      · rfl

end Graph

/-! ### A lattice-ordered group satisfying the conditions -/

section Model

-- The graph whose vertices are the naturals and the pairs of naturals, each pair being joined to
-- its first entry by an edge marked `true` and to its second entry by an edge marked `false`.
private def src (e : Bool × ℕ × ℕ) : ℕ ⊕ ℕ × ℕ := .inr e.2
private def entry (b : Bool) (p : ℕ × ℕ) : ℕ := if b then p.1 else p.2
private def tgt (e : Bool × ℕ × ℕ) : ℕ ⊕ ℕ × ℕ := .inl (entry e.1 e.2)

private abbrev num (a : ℕ) : LIdeal (GraphGroup src tgt) := vert src tgt {.inl a}
private abbrev nums : LIdeal (GraphGroup src tgt) := vert src tgt (Set.range .inl)
private abbrev pairs : LIdeal (GraphGroup src tgt) := vert src tgt (Set.range .inr)
private abbrev marked (b : Bool) : LIdeal (GraphGroup src tgt) := edges src tgt {e | e.1 = b}
private abbrev graphOf (R : ℕ → ℕ → Prop) : LIdeal (GraphGroup src tgt) :=
  vert src tgt (Sum.inr '' {p | R p.1 p.2})
private abbrev below (k : ℕ) : LIdeal (GraphGroup src tgt) := vert src tgt (Sum.inl '' {a | a < k})

private theorem pt_nums {x} : Pt nums x ↔ ∃ a, x = num a := by
  rw [pt_vert, Set.exists_range_iff]

private theorem pt_pairs {x} : Pt pairs x ↔ ∃ p, x = vert src tgt {.inr p} := by
  rw [pt_vert, Set.exists_range_iff]

private theorem num_le {a b : ℕ} : num a ≤ num b ↔ a = b := by
  rw [vert_le]
  simp [eq_comm]

private theorem below_le {k a : ℕ} : below k ≤ num a ↔ a < k := by
  rw [vert_le]
  simp

private theorem adj_entry {b : Bool} {p : ℕ × ℕ} {a : ℕ} :
    Adj (marked b) (vert src tgt {.inr p}) (num a) ↔ entry b p = a := by
  rw [adj_iff (by simp) (by simp [tgt])]
  simp [src, tgt]

private theorem functional_model {b : Bool} : Functional nums pairs (marked b) := by
  intro q hq a ha c hc h1 h2
  obtain ⟨p, rfl⟩ := pt_pairs.mp hq
  obtain ⟨a, rfl⟩ := pt_nums.mp ha
  obtain ⟨c, rfl⟩ := pt_nums.mp hc
  exact num_le.mpr ((adj_entry.mp h1).symm.trans (adj_entry.mp h2))

private theorem rel_graphOf {R : ℕ → ℕ → Prop} {a b : ℕ} :
    Rel pairs (marked true) (marked false) (graphOf R) (num a) (num b) ↔ R a b := by
  constructor
  · rintro ⟨q, hq, h, h1, h2⟩
    obtain ⟨p, rfl⟩ := pt_pairs.mp hq
    rw [← adj_entry.mp h1, ← adj_entry.mp h2]
    simpa [vert_le, entry] using h
  · exact fun h => ⟨_, pt_pairs.mpr ⟨(a, b), rfl⟩, vert_le.mpr ⟨(a, b), h, rfl⟩,
      adj_entry.mpr rfl, adj_entry.mpr rfl⟩

private theorem standard_model : Standard nums pairs (marked true) (marked false)
    (graphOf fun a b => b = a + 1) num where
  pt _ := pt_nums
  inj _ _ := num_le.mp
  full R := ⟨graphOf R, fun _ _ => rel_graphOf⟩
  next _ _ := rel_graphOf

private theorem rules_model (k : ℕ) : Rules nums pairs (marked true) (marked false)
    (graphOf fun a b => b = a + 1) (below k) where
  isolated := isolated_vert
  isolatedPairs := isolated_vert
  fst := functional_model
  snd := functional_model
  pair a ha b hb := by
    obtain ⟨a, rfl⟩ := pt_nums.mp ha
    obtain ⟨b, rfl⟩ := pt_nums.mp hb
    exact ⟨_, pt_pairs.mpr ⟨(a, b), rfl⟩, adj_entry.mpr rfl, adj_entry.mpr rfl⟩
  zero := by
    refine ⟨num 0, pt_nums.mpr ⟨0, rfl⟩, fun a ha h => ?_, fun y hy h a ha => ?_⟩
    · obtain ⟨a, rfl⟩ := pt_nums.mp ha
      exact (Nat.succ_ne_zero a (rel_graphOf.mp h).symm).elim
    · obtain ⟨a, rfl⟩ := pt_nums.mp ha
      induction a with
      | zero => exact hy
      | succ a ih =>
        have ha := pt_nums.mpr ⟨a, rfl⟩
        exact h _ ha _ (pt_nums.mpr ⟨a + 1, rfl⟩) (rel_graphOf.mpr rfl) (ih ha)
  next a ha := by
    obtain ⟨a, rfl⟩ := pt_nums.mp ha
    exact ⟨num (a + 1), pt_nums.mpr ⟨_, rfl⟩, rel_graphOf.mpr rfl⟩
  func a ha b hb c hc h1 h2 := by
    obtain ⟨a, rfl⟩ := pt_nums.mp ha
    obtain ⟨b, rfl⟩ := pt_nums.mp hb
    obtain ⟨c, rfl⟩ := pt_nums.mp hc
    exact num_le.mpr ((rel_graphOf.mp h1).trans (rel_graphOf.mp h2).symm)
  inj a ha b hb c hc h1 h2 := by
    obtain ⟨a, rfl⟩ := pt_nums.mp ha
    obtain ⟨b, rfl⟩ := pt_nums.mp hb
    obtain ⟨c, rfl⟩ := pt_nums.mp hc
    have h1 := rel_graphOf.mp h1
    have h2 := rel_graphOf.mp h2
    exact num_le.mpr (by omega)
  sep y hy z hz := by
    obtain ⟨_, ⟨a, -, rfl⟩, h1, h2⟩ := vert_sep hy hz
    exact ⟨num a, pt_nums.mpr ⟨a, rfl⟩, h1, h2⟩

end Model

/-! ### Sentences that recognise a natural number -/

section Coding

-- The literals saying that the variables `j, …, j + m` form a chain with `m` strict steps above the
-- variable `5`.
private def steps (m j : ℕ) : List Literal :=
  (true, (5, j)) :: (List.range m).flatMap fun i =>
    [(true, (j + i, j + i + 1)), (false, (j + i + 1, j + i))]

-- If the variables `s, …, s + k` form such a chain, then so do the next `k + 2` variables.
private def chainCNF (k s : ℕ) : CNF :=
  (steps (k + 1) (s + k + 1)).map fun l => ((steps k s).map fun l => (!l.1, l.2)) ++ [l]

private def chainPrefix (k : ℕ) : List Bool :=
  ((List.range (k + 1)).map fun _ => true) ++ (List.range (k + 2)).map fun _ => false

-- The sentence with matrix `M` or `chainCNF`: seven universal quantifiers, the prefix `qs` of `M`,
-- then the prefix of `chainCNF`.
private def sentence (qs : List Bool) (M : CNF) (k : ℕ) : LatticeSentence :=
  (((List.range 7).map fun _ => true) ++ (qs ++ chainPrefix k),
    orCNF M (chainCNF k (7 + qs.length)))

private theorem primrec_steps {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun k => steps (f k) (g k) := by
  have h1 : Primrec fun p : ℕ × ℕ => g p.1 + p.2 :=
    Primrec.nat_add.comp (hg.comp Primrec.fst) Primrec.snd
  have h2 : Primrec fun p : ℕ × ℕ => g p.1 + p.2 + 1 := Primrec.succ.comp h1
  exact Primrec.list_cons.comp ((Primrec.const true).pair ((Primrec.const 5).pair hg))
    (Primrec.list_flatMap (Primrec.list_range.comp hf)
      (Primrec.list_cons.comp ((Primrec.const true).pair (h1.pair h2))
        (Primrec.list_cons.comp ((Primrec.const false).pair (h2.pair h1)) (Primrec.const []))).to₂)

private theorem primrec_sentence (qs : List Bool) (M : CNF) : Primrec (sentence qs M) := by
  have hrep : ∀ (b : Bool) {f : ℕ → ℕ}, Primrec f →
      Primrec fun k => (List.range (f k)).map fun _ => b := fun b f hf =>
    Primrec.list_map (Primrec.list_range.comp hf) (Primrec.const b).to₂
  have hneg : Primrec fun k => (steps k (7 + qs.length)).map fun l => (!l.1, l.2) :=
    Primrec.list_map (primrec_steps Primrec.id (Primrec.const _))
      ((Primrec.not.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)).to₂
  have hlast : Primrec₂ fun (k : ℕ) (l : Literal) =>
      ((steps k (7 + qs.length)).map fun l => (!l.1, l.2)) ++ [l] :=
    (Primrec.list_append.comp (hneg.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂
  have hchain : Primrec fun k => chainCNF k (7 + qs.length) :=
    Primrec.list_map (primrec_steps Primrec.succ
      (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const _) Primrec.id))) hlast
  refine Primrec.pair (Primrec.list_append.comp (Primrec.const _) (Primrec.list_append.comp
    (Primrec.const qs) (Primrec.list_append.comp (hrep true Primrec.succ)
      (hrep false (Primrec.succ.comp Primrec.succ))))) ?_
  exact Primrec.list_flatMap (Primrec.const M) (Primrec.list_map (hchain.comp Primrec.fst)
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

variable {L : Type} [PartialOrder L]

private theorem run_forall {M : CNF} {rs : List Bool} (l : List ℕ) (j : ℕ) (x : ℕ → L) :
    Run M ((l.map fun _ => true) ++ rs) j x ↔
      ∀ y, (∀ i, i < j ∨ j + l.length ≤ i → y i = x i) → Run M rs (j + l.length) y := by
  induction l generalizing j x with
  | nil =>
    refine ⟨fun h y hy => ?_, fun h => h x fun _ _ => rfl⟩
    rwa [show y = x from funext fun i => hy i (Nat.lt_or_ge i j)]
  | cons a l ih =>
    simp only [List.map_cons, List.cons_append, Run, ih, List.length_cons]
    rw [show j + (l.length + 1) = j + 1 + l.length by omega]
    refine ⟨fun h y hy => h (y j) y fun i hi => ?_, fun h a y hy => h y fun i hi => ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · rw [Function.update_of_ne hij, hy i (by omega)]
    · rw [hy i (by omega), Function.update_of_ne (by omega)]

private theorem run_exists {M : CNF} {rs : List Bool} (l : List ℕ) (j : ℕ) (x : ℕ → L) :
    Run M ((l.map fun _ => false) ++ rs) j x ↔
      ∃ y, (∀ i, i < j ∨ j + l.length ≤ i → y i = x i) ∧ Run M rs (j + l.length) y := by
  have h := run_forall (M := negCNF M) (rs := rs.map (! ·)) l j x
  rw [← not_iff_not, ← run_neg, List.map_append, List.map_map]
  refine h.trans ⟨fun h ⟨y, hy, h'⟩ => (run_neg rs _ y).mp (h y hy) h', fun h y hy =>
    (run_neg rs _ y).mpr fun h' => h ⟨y, hy, h'⟩⟩

private theorem litHolds_steps {m j : ℕ} {x : ℕ → L} : (∀ l ∈ steps m j, LitHolds x l) ↔
    x 5 ≤ x j ∧ ∀ i < m, x (j + i) ≤ x (j + i + 1) ∧ ¬ x (j + i + 1) ≤ x (j + i) := by
  simp only [steps, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false]
  constructor
  · intro h
    exact ⟨(h _ (.inl rfl)).mpr rfl, fun i hi => ⟨(h _ (.inr ⟨i, hi, .inl rfl⟩)).mpr rfl,
      fun h' => Bool.false_ne_true ((h _ (.inr ⟨i, hi, .inr rfl⟩)).mp h')⟩⟩
  · rintro ⟨h0, h⟩ l (rfl | ⟨i, hi, rfl | rfl⟩)
    · exact iff_of_true h0 rfl
    · exact iff_of_true (h i hi).1 rfl
    · exact iff_of_false (h i hi).2 Bool.false_ne_true

private theorem matHolds_chainCNF {k s : ℕ} {x : ℕ → L} : MatHolds (chainCNF k s) x ↔
    ((∀ l ∈ steps k s, LitHolds x l) → ∀ l ∈ steps (k + 1) (s + k + 1), LitHolds x l) := by
  simp only [MatHolds, chainCNF, List.mem_map]
  constructor
  · intro h h1 l hl
    obtain ⟨m, hm, hm'⟩ := h _ ⟨l, hl, rfl⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
      exact (litHolds_neg.mp hm' (h1 n hn)).elim
    · rwa [List.mem_singleton.mp hm] at hm'
  · rintro h _ ⟨l, hl, rfl⟩
    by_cases h1 : ∀ l ∈ steps k s, LitHolds x l
    · exact ⟨l, List.mem_append_right _ (List.mem_singleton_self l), h h1 l hl⟩
    · push Not at h1
      obtain ⟨n, hn, hn'⟩ := h1
      exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hn), litHolds_neg.mpr hn'⟩

omit [PartialOrder L] in
-- Variables from `j` on can be reassigned to follow a given sequence, up to index `j + m`.
private theorem exists_reassign (x c : ℕ → L) (j m : ℕ) :
    ∃ y : ℕ → L, (∀ i, i < j ∨ j + m < i → y i = x i) ∧ ∀ i ≤ m, y (j + i) = c i :=
  ⟨fun i => if j ≤ i ∧ i ≤ j + m then c (i - j) else x i, fun i hi => ite_eq_right (by omega),
    fun i hi => (ite_eq_left (by omega)).trans (by rw [Nat.add_sub_cancel_left])⟩

private theorem chain_iff_steps {m j : ℕ} (hj : 5 < j) (x : ℕ → L) : Chain m (x 5) ↔
    ∃ y, (∀ i, i < j ∨ j + m < i → y i = x i) ∧ ∀ l ∈ steps m j, LitHolds y l := by
  simp only [litHolds_steps]
  constructor
  · rintro ⟨c, hc0, hc⟩
    obtain ⟨y, hy, hyc⟩ := exists_reassign x c j m
    refine ⟨y, hy, ?_, fun i hi => ?_⟩
    · rwa [hy 5 (.inl hj), ← Nat.add_zero j, hyc 0 (Nat.zero_le m)]
    · rw [hyc i hi.le, Nat.add_assoc, hyc (i + 1) hi]
      exact hc i hi
  · rintro ⟨y, hy, h0, h⟩
    exact ⟨fun i => y (j + i), hy 5 (.inl hj) ▸ h0, h⟩

private theorem run_chainCNF {k s : ℕ} (hs : 5 < s) (x : ℕ → L) :
    Run (chainCNF k s) (chainPrefix k) s x ↔ (Chain k (x 5) → Chain (k + 1) (x 5)) := by
  have key : ∀ y : ℕ → L, Run (chainCNF k s) ((List.range (k + 2)).map fun _ => false)
      (s + (k + 1)) y ↔ ∃ z, (∀ i, i < s + k + 1 ∨ s + k + 1 + (k + 1) < i → z i = y i) ∧
        MatHolds (chainCNF k s) z := fun y => by
    have := run_exists (M := chainCNF k s) (rs := []) (List.range (k + 2)) (s + (k + 1)) y
    rwa [List.append_nil, List.length_range] at this
  have hsteps : ∀ {y z : ℕ → L}, (∀ i < s + k + 1, z i = y i) →
      ((∀ l ∈ steps k s, LitHolds z l) ↔ ∀ l ∈ steps k s, LitHolds y l) := fun h => by
    rw [litHolds_steps, litHolds_steps, h 5 (by omega), h s (by omega)]
    refine and_congr_right' (forall₂_congr fun i hi => ?_)
    rw [h (s + i) (by omega), h (s + i + 1) (by omega)]
  rw [chainPrefix, run_forall, List.length_range]
  simp only [key, matHolds_chainCNF]
  constructor
  · intro h hc
    obtain ⟨y, hy, hy'⟩ := (chain_iff_steps hs x).mp hc
    obtain ⟨z, hz, hz'⟩ := h y fun i hi => hy i (by omega)
    rw [← hy 5 (.inl hs)]
    exact (chain_iff_steps (by omega) y).mpr
      ⟨z, hz, hz' ((hsteps fun i hi => hz i (.inl hi)).mpr hy')⟩
  · intro h y hy
    by_cases hc : ∀ l ∈ steps k s, LitHolds y l
    · rw [← hy 5 (.inl hs)] at h
      obtain ⟨z, hz, hz'⟩ := (chain_iff_steps (j := s + k + 1) (by omega) y).mp
        (h ((chain_iff_steps hs y).mpr ⟨y, fun _ _ => rfl, hc⟩))
      exact ⟨z, hz, fun _ => hz'⟩
    · exact ⟨y, fun _ _ => rfl, fun h => (hc h).elim⟩

private theorem run_sentence {qs : List Bool} {M : CNF} (hM : Bounded M (7 + qs.length)) (k : ℕ)
    (x : ℕ → L) : Run (sentence qs M k).2 (sentence qs M k).1 0 x ↔
      ∀ y, (∀ i, 7 ≤ i → y i = x i) → Run M qs 7 y ∨ (Chain k (y 5) → Chain (k + 1) (y 5)) := by
  rw [sentence, run_forall, List.length_range]
  refine forall_congr' fun y => imp_congr (by simp) ?_
  exact run_or (P := fun x => Chain k (x 5) → Chain (k + 1) (x 5)) qs _ (by simpa using hM)
    (fun x y h => by rw [h 5 (by omega)]) (fun x => by
      rw [Nat.zero_add]
      exact run_chainCNF (by omega) x) y

end Coding

/-! ### The reduction from the halting problem -/

section Main

private theorem realizeFrom_iff {G : Type} [CommGroup G] [Lattice G] {M : CNF} {qs : List Bool}
    {k : ℕ} {x : ℕ → LIdeal G} : realizeFrom M qs k (fun i => (x i).1) ↔ Run M qs k x := by
  induction qs generalizing k x with
  | nil => exact Iff.rfl
  | cons q qs ih =>
    have h : ∀ H : LIdeal G, realizeFrom M qs (k + 1) (Function.update (fun i => (x i).1) k H.1) ↔
        Run M qs (k + 1) (Function.update x k H) := fun H => by
      rw [← ih]
      exact iff_of_eq (congrArg _ (Function.comp_update Subtype.val x k H).symm)
    cases q
    · exact ⟨fun ⟨H, hH, h'⟩ => ⟨⟨H, hH⟩, (h ⟨H, hH⟩).mp h'⟩,
        fun ⟨H, h'⟩ => ⟨H.1, H.2, (h H).mpr h'⟩⟩
    · exact ⟨fun h' H => (h H).mp (h' H.1 H.2), fun h' H hH => (h ⟨H, hH⟩).mpr (h' ⟨H, hH⟩)⟩

private theorem LIdeal.exists_isGLB {G : Type} [CommGroup G] [Lattice G] (s : Set (LIdeal G)) :
    ∃ y, IsGLB s y := by
  refine ⟨⟨⨅ H ∈ s, H.1, fun a ha b hb => ?_⟩, fun H hH => ?_, fun K hK => ?_⟩
  · simp only [Subgroup.mem_iInf] at ha ⊢
    exact fun H hH => H.2 a (ha H hH) b hb
  · exact iInf₂_le (f := fun (H : LIdeal G) _ => H.1) H hH
  · exact le_iInf₂ (f := fun (H : LIdeal G) _ => H.1) fun H hH => hK hH

-- One formula says of the variables `0, …, 6`: if the first six satisfy `Rules`, the last one is
-- the natural `b` and the points above the variable `5` are the naturals below `b`, then `g b` is
-- defined.
private theorem exists_query {g : ℕ →. ℕ} (hg : Nat.Partrec g) : ∃ φ : Fml,
    ∀ (L : Type) [PartialOrder L], (∀ s : Set L, ∃ y, IsGLB s y) → ∀ x : ℕ → L,
      (∀ i, x (6 + i) = x 6) → (φ.Holds x ↔
        (Rules (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
          ∀ e b, Standard (x 0) (x 1) (x 2) (x 3) (x 4) e → x 6 = e b →
            (∀ a, x 5 ≤ e a ↔ a < b) → (g b).Dom)) := by
  obtain ⟨φ, hφ⟩ := Def₂.lt 1 0
  obtain ⟨ψ, hψ⟩ := ((def_of_partrec hg 0 1).ex 1).congr
    (P' := fun n _ => (g (n 0)).Dom) fun n _ => by
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, Part.dom_iff_mem]
  refine ⟨.imp rulesF (.imp (ptF 0 6) (.imp
    (.allPt 0 8 (.and (.imp (.le 5 8) φ) (.imp φ (.le 5 8)))) ψ)), fun L _ hL x hx => ?_⟩
  have h1 : ∀ e b, Standard (x 0) (x 1) (x 2) (x 3) (x 4) e → x 6 = e b →
      (ψ.Holds x ↔ (g b).Dom) := fun e b he hb =>
    hψ L e x he (fun _ => b) _ (fun i => (hx _).trans hb) fun _ _ _ => Iff.rfl
  have h2 : ∀ e b, Standard (x 0) (x 1) (x 2) (x 3) (x 4) e → x 6 = e b → ∀ a,
      (φ.Holds (Function.update x 8 (e a)) ↔ a < b) := fun e b he hb a =>
    hφ L e _ (by simpa (disch := decide) only [Function.update_of_ne] using he)
      (Function.update (fun _ => b) 1 a) _ (fun i => by
        rcases eq_or_ne i 1 with rfl | hi
        · simp
        · rw [Function.update_of_ne (by omega), Function.update_of_ne hi, hx, hb])
      fun _ _ _ => Iff.rfl
  simp (disch := decide) only [holds_imp, holds_rulesF, holds_ptF, Fml.allPt, holds_all, holds_and,
    holds_le, Function.update_self, Function.update_of_ne]
  constructor
  · intro h hax e b he hb hF
    refine (h1 e b he hb).mp (h hax (hb ▸ (he.pt _).mpr ⟨b, rfl⟩) fun a ha => ?_)
    obtain ⟨a, rfl⟩ := (he.pt a).mp ha
    rw [h2 e b he hb, hF]
    exact ⟨id, id⟩
  · intro h hax hpt hF
    obtain ⟨e, he⟩ := hax.exists_standard hL
    obtain ⟨b, hb⟩ := (he.pt _).mp hpt
    refine (h1 e b he hb).mpr (h hax e b he hb fun a => ?_)
    have := hF (e a) ((he.pt _).mpr ⟨a, rfl⟩)
    rwa [h2 e b he hb, ← iff_iff_implies_and_implies] at this

end Main

/-- **The elementary theory of l-ideal lattices of abelian l-groups is undecidable.** No algorithm
decides, for every coded first-order sentence `φ` of the language of lattices, whether `φ` holds in
the lattice of `l`-ideals of every lattice-ordered abelian group: the set of these sentences is not
a computable predicate. This answers Kourovka Problem 5.20 in the negative, a result of Medvedev.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, Archive of Solved Problems, Problem 5.20 (A. I. Kokorin)
(not read; unverified); resolution: N. Ya. Medvedev, Elementary theory for l-ideal lattices of
abelian l-groups, Algebra and Logic 44 (2005), 302-312, abstract,
https://doi.org/10.1007/s10469-005-0029-5. -/
public theorem lIdealLatticeTheoryDecidable_refuted : ¬ lIdealLatticeTheoryDecidable := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_query (g := fun m => Nat.Partrec.Code.eval (Denumerable.ofNat _ m) 0)
    (Partrec.nat_iff.mp (Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)))
  obtain ⟨qs, M, hM, hr⟩ := exists_prenex φ (fun i => min i 6) 7 fun i => by omega
  refine ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible
    ⟨fun c => sentence qs M (Encodable.encode c),
      (primrec_sentence qs M).to_comp.comp Computable.encode, fun c => ?_⟩ h)
  have hbot : ∀ (G : Type) [CommGroup G] [Lattice G] [IsOrderedMonoid G],
      IsLIdeal (⊥ : Subgroup G) := fun G _ _ _ a ha b hb => by
    rw [Subgroup.mem_bot.mp ha, mabs_one] at hb
    exact Subgroup.mem_bot.mpr (((le_mabs_self b).trans hb).antisymm
      (inv_le_one'.mp ((inv_le_mabs b).trans hb)))
  have hsentence : ∀ (G : Type) [CommGroup G] [Lattice G] [IsOrderedMonoid G] (k : ℕ),
      (sentence qs M k).HoldsIn G ↔ ∀ y : ℕ → LIdeal G, (∀ i, 7 ≤ i → y i = ⟨⊥, hbot G⟩) →
        (Rules (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) →
          ∀ e b, Standard (y 0) (y 1) (y 2) (y 3) (y 4) e → y 6 = e b →
            (∀ a, y 5 ≤ e a ↔ a < b) → (Nat.Partrec.Code.eval (Denumerable.ofNat _ b) 0).Dom) ∨
          (Chain k (y 5) → Chain (k + 1) (y 5)) := fun G _ _ _ k =>
    (realizeFrom_iff (x := fun _ => ⟨⊥, hbot G⟩)).trans ((run_sentence hM k _).trans
      (forall₂_congr fun y _ => or_congr_left ((hr _ y).trans
        (hφ _ LIdeal.exists_isGLB _ fun i =>
          congrArg y (show min (6 + i) 6 = min 6 6 by omega)))))
  have hc : Nat.Partrec.Code.eval c 0 =
      Nat.Partrec.Code.eval (Denumerable.ofNat _ (Encodable.encode c)) 0 := by
    rw [Denumerable.ofNat_encode]
  refine (iff_of_eq (congrArg Part.Dom hc)).trans ?_
  dsimp only
  generalize Encodable.encode c = k
  constructor
  · intro hk G _ _ _
    refine (hsentence G k).mpr fun y _ => or_iff_not_imp_right.mpr fun hc hax e b he _ hF => ?_
    rw [hax.chain_iff LIdeal.exists_isGLB he hF, hax.chain_iff LIdeal.exists_isGLB he hF] at hc
    rwa [show b = k by omega]
  · intro hv
    have hchain := (rules_model k).chain_iff LIdeal.exists_isGLB standard_model fun a => below_le
    refine ((hsentence _ k).mp (hv (GraphGroup src tgt)) (fun i => match i with
      | 0 => nums | 1 => pairs | 2 => marked true | 3 => marked false
      | 4 => graphOf fun a b => b = a + 1 | 5 => below k | 6 => num k | _ => ⟨⊥, hbot _⟩)
      (fun i hi => ?_)).resolve_right
        (fun hc => Nat.not_succ_le_self k ((hchain _).mp (hc ((hchain k).mpr le_rfl))))
      (rules_model k) num k standard_model rfl fun a => below_le
    match i, hi with
    | i + 7, _ => rfl

end MathlibExt.GroupTheory.LIdealLatticeTheoryKourovka5Problem20Wanted
