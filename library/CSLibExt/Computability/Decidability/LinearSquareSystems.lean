/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Computability.Primrec.List
import CSLibExt.Computability.Decidability.Reductions
import MathlibExt.NumberTheory.DPRM
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Linear and squaring systems over the natural numbers

A linear and squaring system is a finite list of equations in natural-number variables, each a
linear equation with integer coefficients or an equation `x = y ^ 2`. No algorithm decides whether
such a system has a solution.

## Main definitions

* `Equation`: linear and squaring equations.
* `HasSolution`: one assignment satisfies every equation of a system.

## Main results

* `not_tm2Decidable_hasSolution`: solvability is undecidable.

## References

* A. Reynolds, R. Iosif and C. Serban, *Reasoning in the Bernays-Schönfinkel-Ramsey Fragment of
  Separation Logic*, VMCAI 2017, doi:10.1007/978-3-319-52234-0_25 (§3.4).
-/

@[expose] public section

namespace Cslib.Decidability.LinearSquareSystems

/-- **Linear and squaring equations.** The variables $x_0, x_1, x_2, \dots$ range over the natural
numbers, and $x_i$ is written as the natural number $i$. An equation is either linear,
$\sum_j a_j x_{i_j} = b$ with integers $a_j$ and $b$, written `Sum.inl (l, b)` for the list `l` of
the pairs $(a_j, i_j)$, or a squaring equation $x_i = x_j^2$, written `Sum.inr (i, j)`. A system is
a list of equations; it is coded by a natural number through the `Primcodable` instances on
integers, sums, products and lists. -/
abbrev Equation := (List (ℤ × ℕ) × ℤ) ⊕ (ℕ × ℕ)

/-- **Solvability of a linear and squaring system.** A finite system of equations has a solution if
a single assignment of natural numbers to the variables satisfies all of them. Linear equations are
evaluated in the integers. Only the finitely many variables that occur in the system matter, and
the empty system has a solution.

Source: A. Reynolds, R. Iosif and C. Serban, *Reasoning in the Bernays-Schönfinkel-Ramsey Fragment
of Separation Logic*, VMCAI 2017, doi:10.1007/978-3-319-52234-0_25 (§3.4, the opening of the proof
of Theorem 3). -/
def HasSolution (E : List Equation) : Prop :=
  ∃ v : ℕ → ℕ, ∀ e ∈ E, match e with
    | .inl (l, b) => (l.map fun t => t.1 * (v t.2 : ℤ)).sum = b
    | .inr (x, y) => v x = v y ^ 2

section Reduction

/-- Equations with variables in an arbitrary type. -/
private abbrev Eqn (V : Type*) := (List (ℤ × V) × ℤ) ⊕ (V × V)

variable {V W : Type*}

private def Holds (v : V → ℕ) : Eqn V → Prop
  | .inl (l, b) => (l.map fun t => t.1 * (v t.2 : ℤ)).sum = b
  | .inr (x, y) => v x = v y ^ 2

private theorem hasSolution_iff (E : List Equation) :
    HasSolution E ↔ ∃ v : ℕ → ℕ, ∀ e ∈ E, Holds v e :=
  exists_congr fun v => forall₂_congr fun e _ => by rcases e with ⟨l, b⟩ | ⟨x, y⟩ <;> rfl

private def rename (f : V → W) : Eqn V → Eqn W
  | .inl (l, b) => .inl (l.map fun t => (t.1, f t.2), b)
  | .inr (x, y) => .inr (f x, f y)

private theorem holds_rename (f : V → W) (w : W → ℕ) (e : Eqn V) :
    Holds w (rename f e) ↔ Holds (w ∘ f) e := by
  rcases e with ⟨l, b⟩ | ⟨x, y⟩
  · simp [Holds, rename, Function.comp_def]
  · rfl

private def vars : Eqn V → List V
  | .inl (l, _) => l.map Prod.snd
  | .inr (x, y) => [x, y]

private theorem holds_congr {v w : V → ℕ} {e : Eqn V} (h : ∀ x ∈ vars e, v x = w x) :
    Holds v e ↔ Holds w e := by
  rcases e with ⟨l, b⟩ | ⟨x, y⟩
  · have hl : (l.map fun t => t.1 * (v t.2 : ℤ)) = l.map fun t => t.1 * (w t.2 : ℤ) :=
      List.map_congr_left fun t ht => by rw [h t.2 (List.mem_map_of_mem ht)]
    simp only [Holds, hl]
  · simp only [Holds, h x (by simp [vars]), h y (by simp [vars])]

/-- The function `p` of the variables in `α` is the difference of two auxiliary variables in every
solution of a system that is solvable for all values of the variables in `α`. -/
private def Represented {α : Type} (p : (α → ℕ) → ℤ) : Prop :=
  ∃ (K : Type) (E : List (Eqn (α ⊕ K))) (a b : K),
    (∀ v, ∃ w, ∀ e ∈ E, Holds (Sum.elim v w) e) ∧
      ∀ v w, (∀ e ∈ E, Holds (Sum.elim v w) e) → p v = w a - w b

/-- Combine two represented functions through a system `X` in their four auxiliary variables and
`m` further ones. -/
private theorem Represented.combine {α : Type} {f g h : (α → ℕ) → ℤ} (hf : Represented f)
    (hg : Represented g) {m : ℕ} (X : List (Eqn (Fin 4 ⊕ Fin m))) (r s : Fin m)
    (hX : ∀ a b c d : ℕ, ∃ z, ∀ e ∈ X, Holds (Sum.elim ![a, b, c, d] z) e)
    (hh : ∀ v (a b c d : ℕ) z, f v = a - b → g v = c - d →
      (∀ e ∈ X, Holds (Sum.elim ![a, b, c, d] z) e) → h v = z r - z s) : Represented h := by
  obtain ⟨K, E, a, b, hE, hf⟩ := hf
  obtain ⟨L, F, c, d, hF, hg⟩ := hg
  let i : α ⊕ K → α ⊕ (K ⊕ L ⊕ Fin m) := Sum.map id Sum.inl
  let j : α ⊕ L → α ⊕ (K ⊕ L ⊕ Fin m) := Sum.map id (Sum.inr ∘ Sum.inl)
  let k : Fin 4 ⊕ Fin m → α ⊕ (K ⊕ L ⊕ Fin m) :=
    Sum.inr ∘ Sum.elim ![.inl a, .inl b, .inr (.inl c), .inr (.inl d)] (Sum.inr ∘ Sum.inr)
  have hi (v : α → ℕ) (w : K ⊕ L ⊕ Fin m → ℕ) : Sum.elim v w ∘ i = Sum.elim v (w ∘ .inl) := by
    ext (_ | _) <;> rfl
  have hj (v : α → ℕ) (w : K ⊕ L ⊕ Fin m → ℕ) :
      Sum.elim v w ∘ j = Sum.elim v (w ∘ .inr ∘ .inl) := by
    ext (_ | _) <;> rfl
  have hk (v : α → ℕ) (w : K ⊕ L ⊕ Fin m → ℕ) : Sum.elim v w ∘ k =
      Sum.elim ![w (.inl a), w (.inl b), w (.inr (.inl c)), w (.inr (.inl d))]
        (w ∘ .inr ∘ .inr) := by
    ext (x | _)
    · fin_cases x <;> rfl
    · rfl
  have key (v : α → ℕ) (w : K ⊕ L ⊕ Fin m → ℕ) :
      (∀ e ∈ E.map (rename i) ++ F.map (rename j) ++ X.map (rename k), Holds (Sum.elim v w) e) ↔
        (∀ e ∈ E, Holds (Sum.elim v (w ∘ .inl)) e) ∧
          (∀ e ∈ F, Holds (Sum.elim v (w ∘ .inr ∘ .inl)) e) ∧
          ∀ e ∈ X, Holds (Sum.elim ![w (.inl a), w (.inl b), w (.inr (.inl c)),
            w (.inr (.inl d))] (w ∘ .inr ∘ .inr)) e := by
    simp only [List.forall_mem_append, List.forall_mem_map, holds_rename, hi, hj, hk, and_assoc]
  refine ⟨K ⊕ L ⊕ Fin m, E.map (rename i) ++ F.map (rename j) ++ X.map (rename k), .inr (.inr r),
    .inr (.inr s), fun v => ?_, fun v w hw => ?_⟩
  · obtain ⟨x, hx⟩ := hE v
    obtain ⟨y, hy⟩ := hF v
    obtain ⟨z, hz⟩ := hX (x a) (x b) (y c) (y d)
    exact ⟨Sum.elim x (Sum.elim y z), (key _ _).2 ⟨hx, hy, hz⟩⟩
  · obtain ⟨hx, hy, hz⟩ := (key v w).1 hw
    exact hh v _ _ _ _ _ (hf v _ hx) (hg v _ hy) hz

private theorem represented_of_isPoly {α : Type} {p : (α → ℕ) → ℤ} (hp : IsPoly p) :
    Represented p := by
  induction hp with
  | proj i =>
    refine ⟨Fin 2, [.inl ([(1, .inr 0), (-1, .inl i)], 0), .inl ([(1, .inr 1)], 0)], 0, 1,
      fun v => ⟨![v i, 0], by simp [Holds]⟩, fun v w h => ?_⟩
    simp only [List.forall_mem_cons, Holds, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Sum.elim_inl, Sum.elim_inr] at h
    linarith [h.1, h.2.1]
  | const n =>
    refine ⟨Fin 2, [.inl ([(1, .inr 0), (-1, .inr 1)], n)], 0, 1,
      fun v => ⟨![n.toNat, (-n).toNat], ?_⟩, fun v w h => ?_⟩
    · simp [Holds]
      omega
    · simp only [List.forall_mem_cons, Holds, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Sum.elim_inr] at h
      linarith [h.1]
  | sub _ _ hf hg =>
    -- `(a - b) - (c - d) = (a + d) - (b + c)`
    refine hf.combine hg (m := 2)
      [.inl ([(1, .inr 0), (-1, .inl 0), (-1, .inl 3)], 0),
        .inl ([(1, .inr 1), (-1, .inl 1), (-1, .inl 2)], 0)] 0 1
      (fun a b c d => ⟨![a + d, b + c], by simp [Holds]; omega⟩) fun v a b c d z hf hg h => ?_
    simp only [List.forall_mem_cons, Holds, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val] at h
    rw [hf, hg]
    linarith [h.1, h.2.1]
  | mul _ _ hf hg =>
    -- `2 (a - b) (c - d) = (a + c) ^ 2 + (b + d) ^ 2 - (a + d) ^ 2 - (b + c) ^ 2`
    refine hf.combine hg (m := 10)
      [.inl ([(1, .inr 2), (-1, .inl 0), (-1, .inl 2)], 0),
        .inl ([(1, .inr 3), (-1, .inl 1), (-1, .inl 3)], 0),
        .inl ([(1, .inr 4), (-1, .inl 0), (-1, .inl 3)], 0),
        .inl ([(1, .inr 5), (-1, .inl 1), (-1, .inl 2)], 0),
        .inr (.inr 6, .inr 2), .inr (.inr 7, .inr 3), .inr (.inr 8, .inr 4),
        .inr (.inr 9, .inr 5),
        .inl ([(2, .inr 0), (-2, .inr 1), (-1, .inr 6), (-1, .inr 7), (1, .inr 8),
          (1, .inr 9)], 0)] 0 1
      (fun a b c d => ⟨![a * c + b * d, a * d + b * c, a + c, b + d, a + d, b + c, (a + c) ^ 2,
        (b + d) ^ 2, (a + d) ^ 2, (b + c) ^ 2], ?_⟩) fun v a b c d z hf hg h => ?_
    · simp only [List.forall_mem_cons, Holds, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val]
      refine ⟨?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, ?_, by simp⟩ <;>
        push_cast <;> ring
    · simp only [List.forall_mem_cons, Holds, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val] at h
      obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h0, -⟩ := h
      rw [hf, hg]
      have e2 : (z 2 : ℤ) = a + c := by linarith
      have e3 : (z 3 : ℤ) = b + d := by linarith
      have e4 : (z 4 : ℤ) = a + d := by linarith
      have e5 : (z 5 : ℤ) = b + c := by linarith
      have e6 : (z 6 : ℤ) = (a + c) ^ 2 := by rw [h6, Nat.cast_pow, e2]
      have e7 : (z 7 : ℤ) = (b + d) ^ 2 := by rw [h7, Nat.cast_pow, e3]
      have e8 : (z 8 : ℤ) = (a + d) ^ 2 := by rw [h8, Nat.cast_pow, e4]
      have e9 : (z 9 : ℤ) = (b + c) ^ 2 := by rw [h9, Nat.cast_pow, e5]
      rw [e6, e7, e8, e9] at h0
      linarith

/-- A Diophantine set of natural numbers is given by a fixed system with one more equation, which
sets a fixed variable to the element. -/
private theorem exists_system_of_dioph {S : Set ℕ} (hS : Dioph {v : Unit → ℕ | v () ∈ S}) :
    ∃ (E : List Equation) (x : ℕ), ∀ n : ℕ,
      n ∈ S ↔ HasSolution (.inl ([(1, x)], (n : ℤ)) :: E) := by
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨K, E, a, b, hE, hw⟩ := represented_of_isPoly p.isPoly
  -- The variables that occur, and the parameter.
  let x₀ : (Unit ⊕ β) ⊕ K := .inl (.inl ())
  let E' : List (Eqn ((Unit ⊕ β) ⊕ K)) := .inl ([(1, .inr a), (-1, .inr b)], 0) :: E
  let S' : Set ((Unit ⊕ β) ⊕ K) := {x | x ∈ x₀ :: E'.flatMap vars}
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1
    ((List.finite_toSet (x₀ :: E'.flatMap vars)).countable : S'.Countable)
  have hsys (n : ℕ) : HasSolution (.inl ([(1, f x₀)], (n : ℤ)) :: E'.map (rename f)) ↔
      ∃ v, v x₀ = n ∧ ∀ e ∈ E', Holds v e := by
    have h (w : ℕ → ℕ) : (∀ e ∈ (.inl ([(1, f x₀)], (n : ℤ)) :: E'.map (rename f) : List Equation),
        Holds w e) ↔ w (f x₀) = n ∧ ∀ e ∈ E', Holds (w ∘ f) e := by
      rw [List.forall_mem_cons, List.forall_mem_map]
      simp only [holds_rename]
      refine and_congr_left fun _ => ?_
      simp [Holds]
    simp only [hasSolution_iff, h]
    constructor
    · rintro ⟨w, hx, hE⟩
      exact ⟨w ∘ f, hx, hE⟩
    · rintro ⟨v, hx, hE⟩
      have : Nonempty ((Unit ⊕ β) ⊕ K) := ⟨x₀⟩
      have hinv : ∀ x ∈ S', v (Function.invFunOn f S' (f x)) = v x := fun x hx => by
        rw [hf.leftInvOn_invFunOn hx]
      refine ⟨v ∘ Function.invFunOn f S', (hinv x₀ (by simp [S'])).trans hx, fun e he => ?_⟩
      refine (holds_congr fun x hx => ?_).2 (hE e he)
      exact hinv x (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, he, hx⟩))
  refine ⟨E'.map (rename f), f x₀, fun n => ?_⟩
  have hn : n ∈ S ↔ ∃ t : β → ℕ, p (Sum.elim (fun _ => n) t) = 0 := hp fun _ => n
  rw [hn, hsys]
  have h0 (w : (Unit ⊕ β) ⊕ K → ℕ) :
      Holds w (.inl ([(1, .inr a), (-1, .inr b)], 0)) ↔ (w (.inr a) : ℤ) - w (.inr b) = 0 := by
    simp [Holds, sub_eq_add_neg]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨w, hwE⟩ := hE (Sum.elim (fun _ => n) t)
    refine ⟨Sum.elim (Sum.elim (fun _ => n) t) w, rfl, List.forall_mem_cons.2 ⟨?_, hwE⟩⟩
    rw [h0]
    exact (hw _ w hwE).symm.trans ht
  · rintro ⟨v, hv, hvE⟩
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hvE
    have hsplit : v = Sum.elim (Sum.elim (fun _ => n) (v ∘ .inl ∘ .inr)) (v ∘ .inr) := by
      ext ((_ | _) | _)
      · exact hv
      · rfl
      · rfl
    refine ⟨v ∘ .inl ∘ .inr, ?_⟩
    rw [hsplit] at h2
    rw [hw _ _ h2]
    exact (h0 v).1 h1

end Reduction

/-- **Solvability of linear and squaring systems over the naturals is undecidable.** A linear and
squaring system is a finite conjunction of equations in finitely many variables, all ranging over
$\mathbb N = \{0, 1, 2, \dots\}$. Each equation is either linear, of the form
$\sum_{i=1}^k a_i x_i = b$ with integer coefficients $a_i, b$ and evaluated in $\mathbb Z$, or a
squaring equation $x = y^2$ with variables $x, y$. No multi-stack Turing machine decides, given such
a system, whether a single assignment satisfies every equation; an empty system is solvable.

Source: A. Reynolds, R. Iosif and C. Serban, *Reasoning in the Bernays-Schönfinkel-Ramsey Fragment
of Separation Logic*, VMCAI 2017, doi:10.1007/978-3-319-52234-0_25 (§3.4, the opening of the proof
of Theorem 3). -/
theorem not_tm2Decidable_hasSolution : ¬TM2Decidable HasSolution := by
  intro h
  let S : Set ℕ := {m | Halts (Denumerable.ofNat (Nat.Partrec.Code × ℕ) m)}
  have hS : REPred fun m => m ∈ S := by
    have hc : Computable (Denumerable.ofNat (Nat.Partrec.Code × ℕ)) := Computable.ofNat _
    exact (Nat.Partrec.Code.eval_part.comp (Computable.fst.comp hc)
      (Computable.snd.comp hc)).dom_re
  obtain ⟨E, x, hE⟩ :=
    exists_system_of_dioph ((MathlibExt.NumberTheory.DPRMWanted.dprm_theorem S).1 hS)
  refine not_tm2Decidable_halts (tm2Decidable_of_manyOneReducible
    ⟨fun c => .inl ([(1, x)], (Encodable.encode c : ℤ)) :: E, ?_, fun c => ?_⟩ h)
  · have hcast : Primrec fun n : ℕ => (n : ℤ) :=
      Primrec.encode_iff.1 (Primrec.nat_double.of_eq fun _ => rfl)
    exact (Primrec.list_cons.comp (Primrec.sumInl.comp ((Primrec.const _).pair
      (hcast.comp Primrec.encode))) (Primrec.const E)).to_comp
  · rw [← hE]
    change _ ↔ Halts (Denumerable.ofNat (Nat.Partrec.Code × ℕ) (Encodable.encode c))
    rw [Denumerable.ofNat_encode]

end Cslib.Decidability.LinearSquareSystems
