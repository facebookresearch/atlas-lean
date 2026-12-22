/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.EvalQBF

/-!
# Tseitin encoding of ranked gate circuits

A gate is an AND or an OR of literals on wires. A ranked circuit (`Circuit`) assigns a gate to
every internal wire, whose inputs are input wires or internal wires of strictly smaller rank; its
value on an input (`Circuit.val`) is the unique solution of the gate equations
(`Circuit.val_spec`, `Circuit.eq_val`).

`Circuit.cnf` is the Tseitin encoding of a circuit together with output gates: one variable per
internal wire, and clauses forcing every internal variable and every output variable to equal its
gate. Quantifying the internal variables existentially gives exactly the statement that every
output variable equals its gate evaluated on the circuit's values (`Circuit.evalQBF_cnf`).

Source: G. S. Tseitin, "On the complexity of derivation in propositional calculus", Studies in
Constructive Mathematics and Mathematical Logic, Part 2, 1968, 115-125.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF

open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete Cslib.Logic.LegacyPL

/-! ### Gates -/

/-- **Gates.** A gate over wires of type $\alpha$ is a pair $(o, L)$ of a flag $o$ (true for AND,
false for OR) and a list $L$ of literals $(w, b)$, each a wire $w \in \alpha$ with a polarity
$b$. -/
abbrev Gate (α : Type*) := Bool × List (α × Bool)

namespace Gate

variable {α β : Type*}

/-- **Value of a gate.** Under a wire assignment $f : \alpha \to \mathrm{Bool}$, a literal
$(w, b)$ is true when $f(w) = b$; the gate $(o, L)$ has value true iff all literals of $L$ are
true (if $o$ is true) or some literal of $L$ is true (if $o$ is false). -/
def eval (f : α → Bool) (g : Gate α) : Bool :=
  if g.1 then g.2.all (fun l => f l.1 == l.2) else g.2.any (fun l => f l.1 == l.2)

/-- **Renaming the wires of a gate.** For $m : \alpha \to \beta$ and a gate $(o, L)$, the gate
$(o, L')$ where $L'$ replaces every literal $(w, b)$ of $L$ by $(m(w), b)$. -/
def map (m : α → β) (g : Gate α) : Gate β := (g.1, g.2.map fun l => (m l.1, l.2))

private theorem eval_map (m : α → β) (f : β → Bool) (g : Gate α) : (g.map m).eval f = g.eval (f ∘ m)
    := by
  rcases g with ⟨o, L⟩
  cases o <;> simp [map, eval, Function.comp_def]

private theorem eval_congr {f f' : α → Bool} {g : Gate α} (h : ∀ l ∈ g.2, f l.1 = f' l.1) :
    g.eval f = g.eval f' := by
  rcases g with ⟨o, L⟩
  have hl : ∀ l ∈ L, (f l.1 == l.2) = (f' l.1 == l.2) := fun l hl => by rw [h l hl]
  cases o
  · simp only [eval, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨l, hm, h'⟩ => ⟨l, hm, by rw [← hl l hm]; exact h'⟩,
      fun ⟨l, hm, h'⟩ => ⟨l, hm, by rw [hl l hm]; exact h'⟩⟩
  · simp only [eval, ↓reduceIte]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun H l hm => by rw [← hl l hm]; exact H l hm,
      fun H l hm => by rw [hl l hm]; exact H l hm⟩

theorem eval_and_iff (f : α → Bool) (L : List (α × Bool)) :
    eval f (true, L) = true ↔ ∀ l ∈ L, f l.1 = l.2 := by
  simp [eval]

theorem eval_or_iff (f : α → Bool) (L : List (α × Bool)) :
    eval f (false, L) = true ↔ ∃ l ∈ L, f l.1 = l.2 := by
  simp [eval]

end Gate

/-- **Tseitin clauses of a gate.** For a variable $y$ and a gate $(o, L)$ over variables, the CNF
formula expressing $y \leftrightarrow \bigwedge L$ (if $o$ is true) or $y \leftrightarrow \bigvee L$
(if $o$ is false): for AND, the clause $y \vee \bigvee_{\ell \in L} \neg\ell$ and the clauses
$\neg y \vee \ell$ for $\ell \in L$; for OR, the clause $\neg y \vee \bigvee_{\ell \in L} \ell$ and
the clauses $\neg \ell \vee y$ for $\ell \in L$. Here $\neg (v, b) = (v, \neg b)$. -/
def defClauses (y : ℕ) (g : Gate ℕ) : CNF :=
  if g.1 then ((y, true) :: g.2.map fun l => (l.1, !l.2)) :: g.2.map fun l => [(y, false), l]
  else ((y, false) :: g.2) :: g.2.map fun l => [(l.1, !l.2), (y, true)]

/-- The Tseitin clauses of a gate are satisfied iff the defined variable equals the gate. -/
theorem satisfies_defClauses (σ : ℕ → Bool) (y : ℕ) (g : Gate ℕ) :
    CNF.Satisfies σ (defClauses y g) ↔ σ y = g.eval σ := by
  rcases g with ⟨o, L⟩
  have hne : ∀ a b : Bool, (a = !b) ↔ ¬ a = b := by decide
  cases o
  · have h1 : CNF.Satisfies σ (defClauses y (false, L)) ↔
        (σ y = false ∨ ∃ l ∈ L, σ l.1 = l.2) ∧ ∀ l ∈ L, ¬ σ l.1 = l.2 ∨ σ y = true := by
      simp only [defClauses, Bool.false_eq_true, ↓reduceIte]
      rw [CNF.satisfies_cons, CNFClause.satisfies_cons,
        CNFLiteral.satisfies_def, CNFClause.satisfies_def, CNF.satisfies_def, List.forall_mem_map]
      simp only [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, CNFClause.satisfies_nil,
        or_false, hne]
    have h2 : σ y = Gate.eval σ (false, L) ↔ (σ y = true ↔ ∃ l ∈ L, σ l.1 = l.2) := by
      rw [← Gate.eval_or_iff]
      exact Bool.eq_iff_iff
    rw [h1, h2]
    constructor
    · rintro ⟨hA, hB⟩
      constructor
      · intro hy
        rcases hA with hA | hA
        · rw [hy] at hA
          exact absurd hA (by decide)
        · exact hA
      · rintro ⟨l, hl, hP⟩
        rcases hB l hl with h | h
        · exact absurd hP h
        · exact h
    · intro hiff
      refine ⟨?_, fun l hl => ?_⟩
      · cases hy : σ y
        · exact Or.inl rfl
        · exact Or.inr (hiff.1 hy)
      · by_cases hP : σ l.1 = l.2
        · exact Or.inr (hiff.2 ⟨l, hl, hP⟩)
        · exact Or.inl hP
  · have h1 : CNF.Satisfies σ (defClauses y (true, L)) ↔
        (σ y = true ∨ ∃ l ∈ L, ¬ σ l.1 = l.2) ∧ ∀ l ∈ L, σ y = false ∨ σ l.1 = l.2 := by
      have hm : (∃ l ∈ L.map (fun l => (l.1, !l.2)), σ l.1 = l.2) ↔
          ∃ l ∈ L, ¬ σ l.1 = l.2 := by
        constructor
        · rintro ⟨_, hl, h⟩
          obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hl
          exact ⟨l, hl', (hne _ _).1 h⟩
        · rintro ⟨l, hl, h⟩
          exact ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, (hne _ _).2 h⟩
      simp only [defClauses, ↓reduceIte]
      rw [CNF.satisfies_cons, CNFClause.satisfies_cons,
        CNFLiteral.satisfies_def, CNFClause.satisfies_def, CNF.satisfies_def, List.forall_mem_map]
      simp only [CNFClause.satisfies_cons, CNFLiteral.satisfies_def, CNFClause.satisfies_nil,
        or_false, hm]
    have h2 : σ y = Gate.eval σ (true, L) ↔ (σ y = true ↔ ∀ l ∈ L, σ l.1 = l.2) := by
      rw [← Gate.eval_and_iff]
      exact Bool.eq_iff_iff
    rw [h1, h2]
    constructor
    · rintro ⟨hA, hB⟩
      constructor
      · intro hy l hl
        rcases hB l hl with h | h
        · rw [hy] at h
          exact absurd h (by decide)
        · exact h
      · intro hall
        rcases hA with hA | ⟨l, hl, hP⟩
        · exact hA
        · exact absurd (hall l hl) hP
    · intro hiff
      refine ⟨?_, fun l hl => ?_⟩
      · by_cases hall : ∀ l ∈ L, σ l.1 = l.2
        · exact Or.inl (hiff.2 hall)
        · refine Or.inr ?_
          by_contra hc
          exact hall fun l hl => by_contra fun hP => hc ⟨l, hl, hP⟩
      · cases hy : σ y
        · exact Or.inl rfl
        · exact Or.inr (hiff.1 hy l hl)

private theorem mem_defClauses {y : ℕ} {g : Gate ℕ} {c : CNFClause} (hc : c ∈ defClauses y g)
    {l : ℕ × Bool} (hl : l ∈ c) : l.1 = y ∨ ∃ l' ∈ g.2, l.1 = l'.1 := by
  rcases g with ⟨o, L⟩
  cases o
  · simp only [defClauses, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨l', hl', rfl⟩
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact Or.inl rfl
      · exact Or.inr ⟨l, hl, rfl⟩
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact Or.inr ⟨l', hl', rfl⟩
      · rw [List.mem_singleton.1 hl]
        exact Or.inl rfl
  · simp only [defClauses, ↓reduceIte, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨l', hl', rfl⟩
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact Or.inl rfl
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
        exact Or.inr ⟨l', hl', rfl⟩
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact Or.inl rfl
      · rw [List.mem_singleton.1 hl]
        exact Or.inr ⟨l', hl', rfl⟩

/-! ### Ranked circuits -/

/-- **Ranked circuits.** A ranked circuit with input wires $\iota$ and internal wires $\nu$
assigns to every internal wire $a$ a gate $g(a)$ over the wires $\iota \sqcup \nu$ and a rank
$r(a) \in \mathbb{N}$, such that every internal wire $b$ occurring in $g(a)$ has $r(b) < r(a)$. -/
structure Circuit (ι ν : Type*) where
  /-- The gate of each internal wire. -/
  gate : ν → Gate (ι ⊕ ν)
  /-- The rank of each internal wire. -/
  rank : ν → ℕ
  /-- Inputs of a gate have smaller rank. -/
  rank_lt : ∀ a, ∀ l ∈ (gate a).2, ∀ b, l.1 = Sum.inr b → rank b < rank a

namespace Circuit

variable {ι ν κ : Type*} (C : Circuit ι ν)

/-- **Approximate values of a circuit.** For an input $x : \iota \to \mathrm{Bool}$, the
approximations $v_0 = \mathrm{false}$ and
$v_{d+1}(a) = g(a)(x \sqcup v_d)$, the gate of $a$ evaluated with input wires given by $x$ and
internal wires by $v_d$. -/
def approx (x : ι → Bool) : ℕ → ν → Bool
  | 0 => fun _ => false
  | d + 1 => fun a => (C.gate a).eval (Sum.elim x (approx x d))

/-- **Value of a circuit.** For an input $x$, the value of the internal wire $a$ is
$v_{r(a)+1}(a)$, the approximation of depth one more than the rank of $a$. -/
def val (x : ι → Bool) (a : ν) : Bool := C.approx x (C.rank a + 1) a

private theorem approx_eq_approx (x : ι → Bool) :
    ∀ (d e : ℕ) (a : ν), C.rank a < d → C.rank a < e → C.approx x d a = C.approx x e a := by
  intro d
  induction d with
  | zero => intro e a h; omega
  | succ d ih =>
    intro e a hd he
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    simp only [approx]
    refine Gate.eval_congr fun l hl => ?_
    rcases hw : l.1 with i | b
    · rfl
    · have := C.rank_lt a l hl b hw
      exact ih e b (by omega) (by omega)

private theorem approx_eq_val (x : ι → Bool) {d : ℕ} {a : ν} (h : C.rank a < d) :
    C.approx x d a = C.val x a :=
  C.approx_eq_approx x d _ a h (by omega)

/-- The circuit's values solve the gate equations. -/
theorem val_spec (x : ι → Bool) (a : ν) :
    C.val x a = (C.gate a).eval (Sum.elim x (C.val x)) := by
  change C.approx x (C.rank a + 1) a = _
  simp only [approx]
  refine Gate.eval_congr fun l hl => ?_
  rcases hw : l.1 with i | b
  · rfl
  · exact C.approx_eq_val x (C.rank_lt a l hl b hw)

/-- The circuit's values are the only solution of the gate equations. -/
private theorem eq_val (x : ι → Bool) {v : ν → Bool}
    (hv : ∀ a, v a = (C.gate a).eval (Sum.elim x v)) : v = C.val x := by
  have key : ∀ n, ∀ a, C.rank a < n → v a = C.val x a := by
    intro n
    induction n with
    | zero => intro a h; omega
    | succ n ih =>
      intro a ha
      rw [hv a, C.val_spec x a]
      refine Gate.eval_congr fun l hl => ?_
      rcases hw : l.1 with i | b
      · rfl
      · have := C.rank_lt a l hl b hw
        exact ih b (by omega)
  exact funext fun a => key _ a (Nat.lt_succ_self _)

/-- **Output function of a circuit with output gates.** For output gates
$h : \kappa \to \mathrm{Gate}(\iota \sqcup \nu)$ and an input $x$, the output at $j \in \kappa$ is
$h(j)$ evaluated with input wires given by $x$ and internal wires by the circuit's values on
$x$. -/
def out (h : κ → Gate (ι ⊕ ν)) (x : ι → Bool) (j : κ) : Bool :=
  (h j).eval (Sum.elim x (C.val x))

/-- **Tseitin encoding of a circuit with output gates.** Given lists `as` of internal wires and
`js` of outputs, output gates $h$, and variable locations $x_\ell(i)$ of the inputs,
$a_\ell(a)$ of the internal wires and $y_\ell(j)$ of the outputs, the CNF formula made of the
Tseitin clauses of $a_\ell(a) \leftrightarrow g(a)$ for $a$ in `as` followed by those of
$y_\ell(j) \leftrightarrow h(j)$ for $j$ in `js`, every wire $w$ being read as the variable
$x_\ell(w)$ or $a_\ell(w)$. -/
def cnf (h : κ → Gate (ι ⊕ ν)) (as : List ν) (js : List κ) (xl : ι → ℕ) (al : ν → ℕ)
    (yl : κ → ℕ) : CNF :=
  as.flatMap (fun a => defClauses (al a) ((C.gate a).map (Sum.elim xl al))) ++
    js.flatMap (fun j => defClauses (yl j) ((h j).map (Sum.elim xl al)))

theorem satisfies_cnf (h : κ → Gate (ι ⊕ ν)) (as : List ν) (js : List κ) (xl : ι → ℕ)
    (al : ν → ℕ) (yl : κ → ℕ) (σ : ℕ → Bool) :
    CNF.Satisfies σ (C.cnf h as js xl al yl) ↔
      (∀ a ∈ as, σ (al a) = (C.gate a).eval (σ ∘ Sum.elim xl al)) ∧
        ∀ j ∈ js, σ (yl j) = (h j).eval (σ ∘ Sum.elim xl al) := by
  simp only [cnf, CNF.satisfies_append]
  rw [satisfies_flatMap, satisfies_flatMap]
  simp only [satisfies_defClauses, Gate.eval_map]

theorem mem_vars_cnf {h : κ → Gate (ι ⊕ ν)} {as : List ν} {js : List κ} {xl : ι → ℕ}
    {al : ν → ℕ} {yl : κ → ℕ} {c : CNFClause} (hc : c ∈ C.cnf h as js xl al yl)
    {l : ℕ × Bool} (hl : l ∈ c) :
    (∃ i, l.1 = xl i) ∨ (∃ a, l.1 = al a) ∨ (∃ j, l.1 = yl j) := by
  have hw : ∀ (g : Gate (ι ⊕ ν)) (l' : ℕ × Bool), l' ∈ (g.map (Sum.elim xl al)).2 →
      (∃ i, l'.1 = xl i) ∨ (∃ a, l'.1 = al a) := by
    intro g l' hl'
    simp only [Gate.map, List.mem_map] at hl'
    obtain ⟨w, -, rfl⟩ := hl'
    rcases w with ⟨i | a, b⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  simp only [cnf, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨a, -, hc⟩ | ⟨j, -, hc⟩
  · rcases mem_defClauses hc hl with h1 | ⟨l', hl', h2⟩
    · exact Or.inr (Or.inl ⟨a, h1⟩)
    · rcases hw _ l' hl' with ⟨i, hi⟩ | ⟨a', ha'⟩
      · exact Or.inl ⟨i, h2.trans hi⟩
      · exact Or.inr (Or.inl ⟨a', h2.trans ha'⟩)
  · rcases mem_defClauses hc hl with h1 | ⟨l', hl', h2⟩
    · exact Or.inr (Or.inr ⟨j, h1⟩)
    · rcases hw _ l' hl' with ⟨i, hi⟩ | ⟨a', ha'⟩
      · exact Or.inl ⟨i, h2.trans hi⟩
      · exact Or.inr (Or.inl ⟨a', h2.trans ha'⟩)

/-- **Quantified Tseitin encoding.** Let `as` list every internal wire and `js` every output, let
the internal locations $a_\ell$ be injective with values in the list of variables $V$, and let no
input location $x_\ell(i)$ and no output location $y_\ell(j)$ lie in $V$. Then the quantified
formula $\exists V$ with the Tseitin encoding as matrix holds under $\sigma$ iff every output
variable has the value of its output gate:
$\sigma(y_\ell(j)) = \mathrm{out}(\sigma \circ x_\ell)(j)$ for all $j$. -/
theorem evalQBF_cnf (h : κ → Gate (ι ⊕ ν)) {as : List ν} {js : List κ}
    (has : ∀ a, a ∈ as) (hjs : ∀ j, j ∈ js) {xl : ι → ℕ} {al : ν → ℕ} {yl : κ → ℕ}
    {V : List ℕ} (hal : Function.Injective al) (halV : ∀ a, al a ∈ V)
    (hxV : ∀ i, xl i ∉ V) (hyV : ∀ j, yl j ∉ V) (σ : ℕ → Bool) :
    EvalQBF (V.map (fun v => (true, v))) (C.cnf h as js xl al yl) σ ↔
      ∀ j, σ (yl j) = C.out h (σ ∘ xl) j := by
  rw [← List.append_nil (V.map _), evalQBF_exists_append]
  simp only [evalQBF_nil, satisfies_cnf]
  constructor
  · rintro ⟨τ, hτ, hgate, hout⟩ j
    have hx : ∀ i, τ (xl i) = σ (xl i) := fun i => hτ _ (hxV i)
    have hv : τ ∘ al = C.val (σ ∘ xl) := by
      refine C.eq_val _ fun a => ?_
      have := hgate a (has a)
      rw [show τ ∘ Sum.elim xl al = Sum.elim (σ ∘ xl) (τ ∘ al) by
        funext w; rcases w with i | a' <;> simp [hx]] at this
      exact this
    have hv' : ∀ a, τ (al a) = C.val (σ ∘ xl) a := fun a => congrFun hv a
    have := hout j (hjs j)
    rw [show τ ∘ Sum.elim xl al = Sum.elim (σ ∘ xl) (C.val (σ ∘ xl)) by
      funext w; rcases w with i | a' <;> simp [hx, hv']] at this
    rw [← hτ _ (hyV j)]
    exact this
  · intro hout
    classical
    let τ : ℕ → Bool := fun u =>
      if hu : ∃ a, al a = u then C.val (σ ∘ xl) hu.choose else σ u
    have hτa : ∀ a, τ (al a) = C.val (σ ∘ xl) a := by
      intro a
      have hu : ∃ a', al a' = al a := ⟨a, rfl⟩
      simp only [τ, hu, ↓reduceDIte]
      rw [hal hu.choose_spec]
    have hτo : ∀ u, u ∉ V → τ u = σ u := by
      intro u hu
      have : ¬ ∃ a, al a = u := fun ⟨a, ha⟩ => hu (ha ▸ halV a)
      simp only [τ, this, ↓reduceDIte]
    have hcomp : τ ∘ Sum.elim xl al = Sum.elim (σ ∘ xl) (C.val (σ ∘ xl)) := by
      funext w
      rcases w with i | a
      · exact hτo _ (hxV i)
      · exact hτa a
    refine ⟨τ, hτo, fun a _ => ?_, fun j _ => ?_⟩
    · rw [hcomp, hτa, C.val_spec]
    · rw [hcomp, hτo _ (hyV j)]
      exact hout j

end Circuit

end Cslib.Complexity.TQBF
