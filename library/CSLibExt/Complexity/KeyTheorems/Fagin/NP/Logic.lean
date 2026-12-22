/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.Defs

/-!
# Relation tables as certificates for existential second-order sentences

The certificate of the `NP` verifier for an existential second-order sentence `(k, φ)` lists the
quantified relations as one bit table. A formula only reads each relation on lists of length at
most `maxArity φ` (`faginEval_congr`), so the table holds, for each relation symbol `j < k` and
each list `l` of vertices of length at most `A ≥ maxArity φ`, one bit at the position
`tablePos m A j l`: the number obtained by Horner's rule in base `m` (the number of vertices) from
the initial accumulator `j (A + 1) + |l|` (which may be at least `m`) and the digits `A - |l|`
zeros followed by the vertices of `l`. For `m > 0`, positions of different entries differ
(`tablePos_inj`) and lie below `certLen m A k = k (A + 1) m ^ A`; the empty graph uses a separate
boolean instead of a table.

## Main results

- `faginEval_congr`: the truth of a formula depends only on the relations on short lists.
- `esoSat_of_table`: a table whose relations make `φ` true witnesses the sentence.
- `exists_table_of_esoSat`: a witnessing family of relations gives such a table of length
  `certLen m A k`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP

open MetaMathlibExt.Complexity.KeyTheorems.Fagin

/-- **Quantifier depth.** The quantifier depth of a first-order formula is the largest number of
nested existential quantifiers in it. -/
def qdepth : FaginFO → ℕ
  | .eq _ _ => 0
  | .rel _ _ => 0
  | .not φ => qdepth φ
  | .and φ ψ => max (qdepth φ) (qdepth ψ)
  | .or φ ψ => max (qdepth φ) (qdepth ψ)
  | .exists φ => qdepth φ + 1

/-- **Largest arity.** The largest arity of a first-order formula is the largest length of the
list of variables in one of its atomic formulas $R_i(x_{a_1}, \dots, x_{a_m})$, and $0$ if it has
none. -/
def maxArity : FaginFO → ℕ
  | .eq _ _ => 0
  | .rel _ args => args.length
  | .not φ => maxArity φ
  | .and φ ψ => max (maxArity φ) (maxArity ψ)
  | .or φ ψ => max (maxArity φ) (maxArity ψ)
  | .exists φ => maxArity φ

/-- **Truth depends only on relations on short lists.** Let $G$ be a graph, $\varphi$ a formula
whose atomic formulas apply relation symbols to at most $A$ variables, and let $S$ and $S'$ be
interpretations of the relation symbols that agree on every list of at most $A$ vertices. Then
$\varphi$ has the same truth value under $S$ and under $S'$, for every assignment $\rho$. -/
theorem faginEval_congr (G : FaginGraph) {A : ℕ} {S S' : ℕ → List (Fin G.1) → Prop}
    (hS : ∀ i (l : List (Fin G.1)), l.length ≤ A → (S i l ↔ S' i l)) :
    ∀ (φ : FaginFO) (ρ : ℕ → Fin G.1), maxArity φ ≤ A →
      (faginEval G ρ S φ ↔ faginEval G ρ S' φ)
  | .eq _ _, _, _ => Iff.rfl
  | .rel i args, ρ, h => hS i (args.map ρ) (by simpa [maxArity] using h)
  | .not φ, ρ, h => not_congr (faginEval_congr G hS φ ρ h)
  | .and φ ψ, ρ, h => and_congr (faginEval_congr G hS φ ρ (le_of_max_le_left h))
      (faginEval_congr G hS ψ ρ (le_of_max_le_right h))
  | .or φ ψ, ρ, h => or_congr (faginEval_congr G hS φ ρ (le_of_max_le_left h))
      (faginEval_congr G hS ψ ρ (le_of_max_le_right h))
  | .exists φ, ρ, h => exists_congr fun a => faginEval_congr G hS φ _ h

/-! ### Positions in base `m` -/

/-- **Numbers in base $m$.** For a base $m$, a leading number $c$ and digits $d_1, \dots, d_r$,
this is the number $(\cdots((c\,m + d_1)\,m + d_2) \cdots)\,m + d_r$ obtained by Horner's rule;
for digits below $m$ it is the number written with $c$ followed by the digits $d_1, \dots, d_r$
in base $m$. -/
def horner (m c : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun a d => a * m + d) c

@[simp] theorem horner_nil (m c : ℕ) : horner m c [] = c := rfl

theorem horner_cons (m c d : ℕ) (ds : List ℕ) :
    horner m c (d :: ds) = horner m (c * m + d) ds := rfl

theorem horner_concat (m c d : ℕ) (ds : List ℕ) :
    horner m c (ds ++ [d]) = horner m c ds * m + d := by
  simp [horner, List.foldl_append]

theorem horner_eq (m c : ℕ) (ds : List ℕ) :
    horner m c ds = c * m ^ ds.length + horner m 0 ds := by
  induction ds using List.reverseRecOn with
  | nil => simp
  | append_singleton ds d ih =>
      rw [horner_concat, horner_concat, ih, List.length_append, List.length_singleton, pow_succ]
      ring

theorem horner_zero_lt {m : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, d < m) :
    horner m 0 ds < m ^ ds.length := by
  induction ds using List.reverseRecOn with
  | nil => simp
  | append_singleton ds d ih =>
      rw [horner_concat, List.length_append, List.length_singleton, pow_succ]
      have h1 := ih fun e he => hds e (List.mem_append_left _ he)
      have h2 := hds d (by simp)
      nlinarith

theorem horner_lt {m c : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, d < m) :
    horner m c ds < (c + 1) * m ^ ds.length := by
  rw [horner_eq]
  have := horner_zero_lt hds
  nlinarith

/-- **Base-$m$ numbers determine their digits.** For $m > 0$, digit lists of the same length with
every digit below $m$ and leading numbers $c, c'$ give the same number by Horner's rule only if
$c = c'$ and the digit lists are equal. -/
theorem horner_inj {m : ℕ} (hm : 0 < m) :
    ∀ (ds ds' : List ℕ) (c c' : ℕ), ds.length = ds'.length → (∀ d ∈ ds, d < m) →
      (∀ d ∈ ds', d < m) → horner m c ds = horner m c' ds' → c = c' ∧ ds = ds' := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil =>
      intro ds' c c' hl _ _ h
      rw [List.length_nil, eq_comm, List.length_eq_zero_iff] at hl
      subst hl
      exact ⟨h, rfl⟩
  | append_singleton ds d ih =>
      intro ds' c c' hl hd hd' h
      obtain ⟨es, e, rfl⟩ : ∃ es e, ds' = es ++ [e] := by
        rcases List.eq_nil_or_concat ds' with h' | ⟨es, e, h'⟩
        · subst h'; simp at hl
        · exact ⟨es, e, by simpa using h'⟩
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
      rw [horner_concat, horner_concat] at h
      have hdm := hd d (by simp)
      have hem := hd' e (by simp)
      have hmod := congrArg (· % m) h
      have hdiv := congrArg (· / m) h
      simp only [Nat.mul_add_mod_of_lt hdm, Nat.mul_add_mod_of_lt hem] at hmod
      simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt hdm, Nat.div_eq_of_lt hem,
        add_zero, mul_comm _ m] at hdiv
      obtain ⟨hc, hds⟩ := ih es c c' hl (fun x hx => hd x (List.mem_append_left _ hx))
        (fun x hx => hd' x (List.mem_append_left _ hx)) hdiv
      exact ⟨hc, by rw [hds, hmod]⟩

/-- **Table code of a relation entry.** The initial Horner accumulator of the table position of an
entry of relation $j$ on a list of length $a$, for lists of length at most $A$: the number
$j (A + 1) + a$, which may be at least the base. -/
def tableCode (A j a : ℕ) : ℕ := j * (A + 1) + a

/-- **Table position of a relation entry.** For $m$ vertices, a length bound $A$, a relation index
$j$ and a list $l$ of vertices, the position of the entry $(j, l)$ in the certificate table is the
number obtained by Horner's rule in base $m$ from the initial accumulator $j (A + 1) + |l|$ and the
digits $A - |l|$ zeros followed by the vertices of $l$. -/
def tablePos (m A j : ℕ) (l : List ℕ) : ℕ :=
  horner m (tableCode A j l.length) (List.replicate (A - l.length) 0 ++ l)

/-- **Length of the certificate table.** For $m$ vertices, a length bound $A$ and $k$ relations,
the table has $k (A + 1) m^A$ bits. -/
def certLen (m A k : ℕ) : ℕ := k * (A + 1) * m ^ A

/-- **Table positions are below the table length.** For $m > 0$ vertices, a relation index
$j < k$ and a list $l$ of at most $A$ vertices (numbers below $m$), the table position of $(j, l)$
is below $k (A + 1) m^A$. -/
theorem tablePos_lt {m A j k : ℕ} {l : List ℕ} (hm : 0 < m) (hj : j < k) (hl : l.length ≤ A)
    (hlm : ∀ d ∈ l, d < m) : tablePos m A j l < certLen m A k := by
  have hds : ∀ d ∈ List.replicate (A - l.length) 0 ++ l, d < m := by
    intro d hd
    rcases List.mem_append.1 hd with h | h
    · rw [(List.mem_replicate.1 h).2]; exact hm
    · exact hlm d h
  have h1 := horner_lt (c := tableCode A j l.length) hds
  have hlen : (List.replicate (A - l.length) 0 ++ l).length = A := by simp; omega
  rw [hlen] at h1
  have h2 : tableCode A j l.length + 1 ≤ k * (A + 1) := by
    unfold tableCode
    have : (j + 1) * (A + 1) ≤ k * (A + 1) := Nat.mul_le_mul_right _ hj
    nlinarith
  calc tablePos m A j l < (tableCode A j l.length + 1) * m ^ A := h1
    _ ≤ k * (A + 1) * m ^ A := Nat.mul_le_mul_right _ h2

/-- **Table positions are injective.** For $m > 0$, two entries $(j, l)$ and $(j', l')$ with
lists of at most $A$ numbers below $m$ have the same table position only if $j = j'$ and
$l = l'$. -/
theorem tablePos_inj {m A j j' : ℕ} {l l' : List ℕ} (hm : 0 < m) (hl : l.length ≤ A)
    (hl' : l'.length ≤ A) (hlm : ∀ d ∈ l, d < m) (hlm' : ∀ d ∈ l', d < m)
    (h : tablePos m A j l = tablePos m A j' l') : j = j' ∧ l = l' := by
  have hds : ∀ (l : List ℕ), (∀ d ∈ l, d < m) → ∀ d ∈ List.replicate (A - l.length) 0 ++ l,
      d < m := by
    intro l hlm d hd
    rcases List.mem_append.1 hd with h | h
    · rw [(List.mem_replicate.1 h).2]; exact hm
    · exact hlm d h
  obtain ⟨hc, hd⟩ := horner_inj hm _ _ _ _ (by simp; omega) (hds l hlm) (hds l' hlm') h
  unfold tableCode at hc
  have hlen : l.length = l'.length := by
    have h1 := congrArg (· % (A + 1)) hc
    simp only [Nat.mul_add_mod_of_lt (Nat.lt_succ_of_le hl),
      Nat.mul_add_mod_of_lt (Nat.lt_succ_of_le hl')] at h1
    exact h1
  have hj : j = j' := by
    rw [hlen] at hc
    have := Nat.add_right_cancel hc
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos A) this
  refine ⟨hj, ?_⟩
  rw [hlen] at hd
  exact List.append_cancel_left hd

/-! ### Relations read off a table -/

/-- **Relations read off a certificate table.** For a graph $G$ with $m$ vertices, a length bound
$A$, a number $k$ of relations and a bit list $w$, relation $j$ holds of a list $l$ of vertices
when $j < k$ and the bit of $w$ at the table position of $(j, l)$ is true (a position beyond the
end of $w$ reads as false). -/
def tableRel (G : FaginGraph) (A k : ℕ) (w : List Bool) (j : ℕ) (l : List (Fin G.1)) : Prop :=
  j < k ∧ w.getD (tablePos G.1 A j (l.map Fin.val)) false = true

/-- **A table witnesses the sentence.** If the relations read off a bit list make $\varphi$ true
in $G$ (with every variable at vertex $0$), then $G$ satisfies the existential second-order
sentence $(k, \varphi)$. -/
theorem esoSat_of_table (G : FaginGraph) (h : 0 < G.1) (k A : ℕ) (φ : FaginFO) (w : List Bool)
    (hw : faginEval G (fun _ => ⟨0, h⟩) (faginBase G (tableRel G A k w)) φ) :
    faginESOSat G h k φ := by
  refine ⟨fun j => tableRel G A k w j.val, ?_⟩
  convert hw using 2
  funext j l
  by_cases hj : j < k
  · simp [hj]
  · simp [hj, tableRel]

theorem getD_ofFn_val {N p : ℕ} (d : ℕ → Bool) (hp : p < N) :
    (List.ofFn fun q : Fin N => d q.val).getD p false = d p := by
  simp [List.getD_eq_getElem?_getD, hp]

/-- **A witnessing family gives a table.** If $G$ (with $m > 0$ vertices) satisfies the existential
second-order sentence $(k, \varphi)$ and $A$ bounds the arities in $\varphi$, then there is a bit
list of length $k (A + 1) m^A$ whose relations make $\varphi$ true in $G$. -/
theorem exists_table_of_esoSat (G : FaginGraph) (h : 0 < G.1) (k A : ℕ) (φ : FaginFO)
    (hA : maxArity φ ≤ A) (hs : faginESOSat G h k φ) :
    ∃ w : List Bool, w.length = certLen G.1 A k ∧
      faginEval G (fun _ => ⟨0, h⟩) (faginBase G (tableRel G A k w)) φ := by
  classical
  obtain ⟨R, hR⟩ := hs
  let d : ℕ → Bool := fun p => decide
    (∃ j, ∃ hj : j < k, ∃ l : List (Fin G.1), l.length ≤ A ∧
      tablePos G.1 A j (l.map Fin.val) = p ∧ R ⟨j, hj⟩ l)
  let w : List Bool := List.ofFn fun p : Fin (certLen G.1 A k) => d p.val
  refine ⟨w, by simp [w], (faginEval_congr G (A := A) ?_ φ _ hA).1 hR⟩
  intro i l hl
  unfold faginBase
  split_ifs with hi
  · exact Iff.rfl
  · have hlm : ∀ d ∈ l.map Fin.val, d < G.1 := by
      intro d hd
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hd
      exact v.isLt
    have hll : (l.map Fin.val).length ≤ A := by simpa using hl
    dsimp only
    by_cases hj : i - 1 < k
    · rw [dite_eq_left hj]
      have hp := tablePos_lt (j := i - 1) h hj hll hlm
      change R ⟨i - 1, hj⟩ l ↔ (i - 1 < k ∧ w.getD _ false = true)
      rw [and_iff_right hj, getD_ofFn_val d hp]
      simp only [d, decide_eq_true_eq]
      constructor
      · intro hr
        exact ⟨i - 1, hj, l, hl, rfl, hr⟩
      · rintro ⟨j', hj', l', hl', he, hr⟩
        have hlm' : ∀ d ∈ l'.map Fin.val, d < G.1 := by
          intro d hd
          obtain ⟨v, -, rfl⟩ := List.mem_map.1 hd
          exact v.isLt
        obtain ⟨rfl, hll'⟩ := tablePos_inj h (by simpa using hl') hll hlm' hlm he
        obtain rfl := List.map_injective_iff.2 Fin.val_injective hll'
        exact hr
    · rw [dite_eq_right hj]
      simp [hj, tableRel]

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP
