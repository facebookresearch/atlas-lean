/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.SentenceInit
public import CSLibExt.Complexity.KeyTheorems.Fagin.MachineData
public import CSLibExt.Complexity.KeyTheorems.Fagin.Bounds

/-!
# NP classes of graphs are existential second-order definable

The hard half of Fagin's theorem. For an isomorphism-closed class `K` such that the bit strings
decoding to a member `(n, t)` of `K` with `|t| = n²` form a problem in NP, the sentence is a
disjunction: for graphs with at least `n₀` vertices, the tableau sentence of the verifier
(`Sentence.Data.tableau`), which guesses a linear order of the vertices and an accepting
computation on the canonical encoding of the graph relabelled along that order; for the finitely
many smaller graphs `(n, t)` in `K` with `|t| = n²`, their isomorphism types.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

open NFO Arith Sentence Turing Cslib.Complexity.DenseSAT MetaMathlibExt.BitstringEncoding
  Cslib.Complexity.CookLevin.Situation

/-! ### Canonical encodings -/

theorem faginEncodings_bitEncode {K : Set FaginGraph} {G : FaginGraph}
    (hG : G.2.length = G.1 * G.1) : faginEncodings K (bitEncode G) = true ↔ G ∈ K := by
  classical
  simp only [faginEncodings, decide_eq_true_eq]
  constructor
  · rintro ⟨G', hG', hdec, -⟩
    rw [bitDecode_bitEncode] at hdec
    obtain rfl := Option.some.inj hdec
    exact hG'
  · intro h
    exact ⟨G, h, bitDecode_bitEncode G, hG⟩

/-! ### Small graphs -/

/-- **All bit lists of a given length.** The list of all lists of booleans of length $k$. -/
def boolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (boolLists k).flatMap fun l => [false :: l, true :: l]

theorem mem_boolLists {k : ℕ} {l : List Bool} : l ∈ boolLists k ↔ l.length = k := by
  induction k generalizing l with
  | zero => cases l <;> simp [boolLists]
  | succ k ih =>
    cases l with
    | nil => simp [boolLists]
    | cons b l => cases b <;> simp [boolLists, ih]

open Classical in
/-- **Isomorphism types of the small members.** For a class $K$ of graphs and a number $n_0$, the
list of the isomorphism-type sentences of the graphs $(m, t) \in K$ with $m < n_0$ and $|t| = m^2$.
-/
noncomputable def smallSentences (K : Set FaginGraph) (n0 : ℕ) : List NFO :=
  (List.range n0).flatMap fun m =>
    ((boolLists (m * m)).filter fun t => decide ((m, t) ∈ K)).map fun t => isoType (m, t)

theorem eval_smallSentences {K : Set FaginGraph} (hK : faginIsoClosed K) (n0 : ℕ)
    {G : FaginGraph} (hG : G.2.length = G.1 * G.1) (extra : ℕ → List (Fin G.1) → Prop)
    (ρ : ℕ → Fin G.1) :
    Eval (faginBase G extra) (disj (smallSentences K n0)) ρ ↔ G.1 < n0 ∧ G ∈ K := by
  rw [eval_disj]
  constructor
  · rintro ⟨φ, hφ, h⟩
    simp only [smallSentences, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hφ
    obtain ⟨m, hm, t, ⟨-, htK⟩, rfl⟩ := hφ
    rw [eval_isoType] at h
    have h1 : m = G.1 := h.1
    exact ⟨h1 ▸ hm, hK _ htK _ h⟩
  · rintro ⟨hn, hGK⟩
    refine ⟨isoType G, ?_, ?_⟩
    · simp only [smallSentences, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      exact ⟨G.1, hn, G.2, ⟨mem_boolLists.2 hG, hGK⟩, rfl⟩
    · rw [eval_isoType]
      exact ⟨rfl, Equiv.refl _, fun _ _ => Iff.rfl⟩

/-! ### Relations describing an accepting tableau -/

/-- **The relations of an accepting tableau.** For tableau data $D$, a number $n$ of vertices and
codes $\mathrm{lab}$, $\mathrm{cell}$, relation $j$ (relation symbol $j + 1$) on lists of vertices
is: the standard order for $j = 0$; addition and multiplication of base-$n$ values on triples of
$k_2$-tuples for $j = 1, 2$; for $j = 3$, the pairs $(v, i)$ such that bit $i$ of $v + 1$ is set;
for $4 \le j < 4 + A_0$, the $k_1$-tuples of value $t$ with $\mathrm{lab}(t) = j - 4$; for
$4 + A_0 \le j < 4 + A_0 + K g$, writing $j - 4 - A_0 = s g + c$ with $c < g$, the concatenations of
a $k_1$-tuple of value $t$ and a $k_2$-tuple of value $i$ with $\mathrm{cell}(t, s, i) = c$; and
empty beyond. -/
noncomputable def tabRels (D : Data) (n : ℕ) (lab : ℕ → ℕ) (cell : ℕ → ℕ → ℕ → ℕ) (j : ℕ)
    (l : List (Fin n)) : Prop :=
  if j = 0 then ∃ a b : Fin n, l = [a, b] ∧ a < b
  else if j = 1 then ∃ a b c : List (Fin n), l = a ++ b ++ c ∧ a.length = D.k2 ∧
    b.length = D.k2 ∧ c.length = D.k2 ∧ tval n a + tval n b = tval n c
  else if j = 2 then ∃ a b c : List (Fin n), l = a ++ b ++ c ∧ a.length = D.k2 ∧
    b.length = D.k2 ∧ c.length = D.k2 ∧ tval n a * tval n b = tval n c
  else if j = 3 then ∃ v i : Fin n, l = [v, i] ∧ Nat.testBit (v.val + 1) i.val
  else if j < 4 + D.A0 then l.length = D.k1 ∧ lab (tval n l) = j - 4
  else if j < 4 + D.A0 + D.KK * D.g then l.length = D.k1 + D.k2 ∧
    cell (tval n (l.take D.k1)) ((j - 4 - D.A0) / D.g) (tval n (l.drop D.k1)) =
      (j - 4 - D.A0) % D.g
  else False

section TabRels

variable {D : Data} {n : ℕ} {lab : ℕ → ℕ} {cell : ℕ → ℕ → ℕ → ℕ}

theorem tabRels_beyond {j : ℕ} (hj : D.numRel ≤ j) : tabRels D n lab cell j = fun _ => False := by
  funext l
  simp only [Data.numRel] at hj
  unfold tabRels
  split_ifs <;> first | omega | rfl

private theorem append3_inj {a b c a' b' c' : List (Fin n)} {m : ℕ} (ha : a.length = m)
    (hb : b.length = m) (ha' : a'.length = m) (hb' : b'.length = m)
    (h : a ++ b ++ c = a' ++ b' ++ c') : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [ha, hb, ha', hb'])
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by rw [ha, ha'])
  exact ⟨h3, h4, h2⟩

theorem std_tabRels (G : FaginGraph) :
    Std D (faginBase G (fun j l => tabRels D G.1 lab cell j l)) := by
  refine ⟨fun a b => ?_, fun a b c ha hb hc => ?_, fun a b c ha hb hc => ?_, fun v i => ?_⟩
  · simp only [faginBase, ltS, tabRels]
    simp
  · simp only [faginBase, addS, tabRels]
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, show (2 - 1 : ℕ) = 1 by rfl,
      show (1 : ℕ) ≠ 0 by decide]
    constructor
    · rintro ⟨a', b', c', h, ha', hb', hc', hsum⟩
      obtain ⟨rfl, rfl, rfl⟩ := append3_inj ha hb ha' hb' h
      exact hsum
    · intro h
      exact ⟨a, b, c, rfl, ha, hb, hc, h⟩
  · simp only [faginBase, mulS, tabRels]
    simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, show (3 - 1 : ℕ) = 2 by rfl,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    constructor
    · rintro ⟨a', b', c', h, ha', hb', hc', hsum⟩
      obtain ⟨rfl, rfl, rfl⟩ := append3_inj ha hb ha' hb' h
      exact hsum
    · intro h
      exact ⟨a, b, c, rfl, ha, hb, hc, h⟩
  · simp only [faginBase, cntS, tabRels]
    simp

theorem faginBase_of_ne_zero (G : FaginGraph) (extra : ℕ → List (Fin G.1) → Prop) {i : ℕ}
    (hi : i ≠ 0) : faginBase G extra i = extra (i - 1) := by
  simp [faginBase, hi]

theorem labS_tabRels (G : FaginGraph) {u : ℕ} (hu : u < D.A0) (v : List (Fin G.1)) :
    faginBase G (fun j l => tabRels D G.1 lab cell j l) (labS u) v ↔
      v.length = D.k1 ∧ lab (tval G.1 v) = u := by
  rw [faginBase_of_ne_zero G _ (by simp [labS])]
  rw [show labS u - 1 = 4 + u by simp only [labS]; omega]
  unfold tabRels
  split_ifs <;> omega

theorem cellS_tabRels (G : FaginGraph) {s c : ℕ} (hs : s < D.KK) (hc : c < D.g)
    (v w : List (Fin G.1)) (hv : v.length = D.k1) :
    faginBase G (fun j l => tabRels D G.1 lab cell j l) (D.cellS s c) (v ++ w) ↔
      w.length = D.k2 ∧ cell (tval G.1 v) s (tval G.1 w) = c := by
  have hsg : s * D.g + c < D.KK * D.g := by
    calc s * D.g + c < s * D.g + D.g := by omega
      _ = (s + 1) * D.g := by ring
      _ ≤ D.KK * D.g := Nat.mul_le_mul_right _ hs
  have hdiv : (s * D.g + c) / D.g = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]
  have hmod : (s * D.g + c) % D.g = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  rw [faginBase_of_ne_zero G _ (by simp [Data.cellS])]
  change tabRels D G.1 lab cell (D.cellS s c - 1) (v ++ w) ↔ _
  rw [show D.cellS s c - 1 = 4 + D.A0 + (s * D.g + c) by simp only [Data.cellS]; omega]
  unfold tabRels
  split_ifs <;> first | omega |
    (rw [show 4 + D.A0 + (s * D.g + c) - 4 - D.A0 = s * D.g + c by omega, hdiv, hmod,
      List.take_left' hv, List.drop_left' hv, List.length_append, hv]
     constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩)

end TabRels

/-! ### The tableau sentence for large graphs -/

section Large

variable {K : Set FaginGraph} {p : Polynomial ℕ} {R : List Bool × List Bool → Bool}
  (V : TM2ComputableInPolyTime Verifier.pairEncode (fun b : Bool => [b]) R)

/-- **Size conditions for the tableau sentence.** For a verifier $V$ with window depth $d$ and time
bound $q$, a certificate bound $p$, exponents $k_1$, $k_2$ and a number $n$ of vertices, with $b$
the number of binary digits of $n$ and $X = 2b + 1 + 3n^2$: $n \ge 2$, $k_1 \ge 1$, $k_2 \ge 3$,
$d < n$, every coefficient of $p$ is below $n$, $q(X + 1 + p(X)) \le n^{k_1} - 1$, and
$X + 1 + p(X) + n^{k_1} d + 1 \le n^{k_2}$. -/
structure Params (p : Polynomial ℕ) (k1 k2 n : ℕ) : Prop where
  two_le : 2 ≤ n
  k1_pos : 1 ≤ k1
  k2_ge : 3 ≤ k2
  d_lt : depth V.tm < n
  co_lt : ∀ c ∈ coeffList p, c < n
  hT : V.time.eval (2 * n.size + 1 + 3 * (n * n) + 1 + p.eval (2 * n.size + 1 + 3 * (n * n))) ≤
    n ^ k1 - 1
  hH : 2 * n.size + 1 + 3 * (n * n) + 1 + p.eval (2 * n.size + 1 + 3 * (n * n)) +
    (n ^ k1 - 1 + 1) * depth V.tm + 1 ≤ n ^ k2

variable {V}

theorem Params.large {k1 k2 n : ℕ} (h : Params V p k1 k2 n) :
    Large (machineData V p k1 k2) (n := n) :=
  ⟨h.two_le, h.k1_pos, h.k2_ge, h.d_lt⟩

theorem Params.cap {k1 k2 n : ℕ} (h : Params V p k1 k2 n) :
    2 * n.size + 1 + 3 * (n * n) +
      hornerVal (machineData V p k1 k2).coeffs (2 * n.size + 1 + 3 * (n * n)) + 2 ≤
      n ^ (machineData V p k1 k2).k2 := by
  have := h.hH
  change _ ≤ n ^ k2
  change 2 * n.size + 1 + 3 * (n * n) + hornerVal (coeffList p) _ + 2 ≤ _
  rw [hornerVal_coeffList]
  omega

/-- **Members of the class satisfy the tableau sentence.** Suppose that the bit strings $x$ that
decode to a graph $(n, t) \in K$ with $|t| = n^2$ are exactly those for which some certificate $w$
with $|w| \le p(|x|)$ makes the relation $R$ computed by the verifier $V$ true. If $G \in K$ has an
edge table of length $n^2$ for its number $n$ of vertices and satisfies the size conditions for
exponents $k_1$, $k_2$, then for every assignment there are extra relations, empty beyond the number
of relations of the tableau data of $V$, under which $G$ satisfies the tableau sentence of that data
with that assignment. -/
theorem tableau_of_mem (hLR : ∀ x, faginEncodings K x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    {k1 k2 : ℕ} {G : FaginGraph} (hG : G.2.length = G.1 * G.1) (hP : Params V p k1 k2 G.1)
    (hGK : G ∈ K) (ρ : ℕ → Fin G.1) :
    ∃ extra : ℕ → List (Fin G.1) → Prop, (∀ j, (machineData V p k1 k2).numRel ≤ j →
      extra j = fun _ => False) ∧
      Eval (faginBase G extra) (machineData V p k1 k2).tableau ρ := by
  set D := machineData V p k1 k2 with hD
  have hx : (bitEncode G).length = 2 * G.1.size + 1 + 3 * (G.1 * G.1) := by
    have := Tableau.length_bitEncode_graph G.1 G.2
    rw [hG] at this
    exact this
  obtain ⟨y, hy, hR⟩ := (hLR _).1 ((faginEncodings_bitEncode hG).2 hGK)
  rw [hx] at hy
  obtain ⟨y, lab, cell, hy', hok⟩ :=
    (tabOK_iff V p k1 k2 G.1 G.2 hG (G.1 ^ k1 - 1) (G.1 ^ k2) hP.hT hP.hH).1 ⟨y, hy, hR⟩
  have hW := machineData_wf V p k1 k2
  have hL := hP.large
  have hn : 0 < G.1 := by have := hP.two_le; omega
  have hpos1 : 0 < G.1 ^ k1 := pow_pos hn _
  refine ⟨fun j l => tabRels D G.1 lab cell j l, fun j hj => tabRels_beyond hj, ?_⟩
  have hS := std_tabRels (D := D) (lab := lab) (cell := cell) G
  rw [eval_tableau hS hL hW]
  have hlabS : ∀ u < D.A0, ∀ v : List (Fin G.1), v.length = D.k1 →
      (faginBase G (fun j l => tabRels D G.1 lab cell j l) (labS u) v ↔
        lab (tval G.1 v) = u) := by
    intro u hu v hv
    rw [labS_tabRels G hu v]
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  have hcellS : ∀ s < D.KK, ∀ c < D.g, ∀ v w : List (Fin G.1), v.length = D.k1 →
      w.length = D.k2 →
      (faginBase G (fun j l => tabRels D G.1 lab cell j l) (D.cellS s c)
        (v ++ w) ↔ cell (tval G.1 v) s (tval G.1 w) = c) := by
    intro s hs c hc v w hv hw
    rw [cellS_tabRels G hs hc v w hv]
    exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩
  obtain ⟨hF, hstep, hacc⟩ := rows_complete hL hW lab cell hlabS hcellS
    (fun t' ht' => hok.lab_lt t' (Nat.le_sub_one_of_lt ht'))
    (fun t' ht' s hs j hj => hok.cell_lt t' (Nat.le_sub_one_of_lt ht') s hs j hj)
    hok.step hok.acc_lab hok.acc_cell
  refine ⟨hF, hstep, hacc, ?_⟩
  refine constPart_complete hS hL hW hG (fun a b => ?_) hP.co_lt hP.cap
    (by change y.length ≤ hornerVal (coeffList p) _; rw [hornerVal_coeffList]; exact hy')
    (fun u hu v hv hv0 => ?_) (fun s hs c hc v w hv hw hv0 => ?_) ρ
  · simp [faginBase, faginEdge]
  · rw [hlabS u hu v hv, hv0, hok.init_lab]
    exact eq_comm
  · rw [hcellS s hs c hc v w hv hw, hv0, hok.init_cell s hs _ (tval_lt hw)]
    exact eq_comm

/-- **Graphs satisfying the tableau sentence are in the class.** Let $K$ be an isomorphism-closed
class of graphs, and suppose that the bit strings $x$ that decode to a graph $(n, t) \in K$ with
$|t| = n^2$ are exactly those for which some certificate $w$ with $|w| \le p(|x|)$ makes the
relation $R$ computed by the verifier $V$ true. If a graph $G$ satisfies the size conditions for
exponents $k_1$, $k_2$ and satisfies the tableau sentence of the tableau data of $V$ for some
interpretation of the extra relations, then $G \in K$. -/
theorem mem_of_tableau (hK : faginIsoClosed K) (hLR : ∀ x, faginEncodings K x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    {k1 k2 : ℕ} {G : FaginGraph} (hP : Params V p k1 k2 G.1)
    (extra : ℕ → List (Fin G.1) → Prop) (ρ : ℕ → Fin G.1)
    (h : Eval (faginBase G extra) (machineData V p k1 k2).tableau ρ) : G ∈ K := by
  set D := machineData V p k1 k2 with hD
  have hW := machineData_wf V p k1 k2
  -- the order
  have hord : Eval (faginBase G extra) (orderAx ltS) ρ := by
    simp only [Data.tableau, eval_conj] at h
    exact h _ (by simp)
  rw [eval_orderAx] at hord
  obtain ⟨hirr, htr, htot⟩ := hord
  obtain ⟨σ, hσ⟩ := exists_perm_of_strictTotal (fun a b => faginBase G extra ltS [a, b])
    hirr htr htot
  -- relabel along the order
  set G' := relabel G σ with hG'
  set e := relabelEquiv G σ with he
  have hfst : G'.1 = G.1 := relabel_fst G σ
  have hG'len : G'.2.length = G'.1 * G'.1 := relabel_length G σ
  set S' : ℕ → List (Fin G'.1) → Prop := fun i l => faginBase G extra i (l.map e.symm)
    with hS'def
  have h' : Eval S' D.tableau (e ∘ ρ) := (eval_equiv e _ ρ).1 h
  have hlt : ∀ a b : Fin G'.1, S' ltS [a, b] ↔ a < b := by
    intro a b
    simp only [hS'def, List.map_cons, List.map_nil]
    rw [show faginBase G extra ltS [e.symm a, e.symm b] ↔ σ (e.symm a) < σ (e.symm b) from
      hσ _ _]
    rw [Fin.lt_def, Fin.lt_def]
    have ha : (σ (e.symm a)).val = a.val := by
      rw [← relabelEquiv_val G σ, ← he, Equiv.apply_symm_apply]
    have hb : (σ (e.symm b)).val = b.val := by
      rw [← relabelEquiv_val G σ, ← he, Equiv.apply_symm_apply]
    rw [ha, hb]
  have hconj := (eval_conj _ _).1 h'
  have hadd := (eval_addAx hlt addS D.k2 (e ∘ ρ)).1 (hconj _ (by simp))
  have hmul := (eval_mulAx hlt addS mulS D.k2 hadd (e ∘ ρ)).1 (hconj _ (by simp))
  have hcnt := (eval_cntAx hlt cntS (e ∘ ρ)).1 (hconj _ (by simp))
  have hS : Std D S' := ⟨hlt, hadd, hmul, hcnt⟩
  have hP' : Params V p k1 k2 G'.1 := hfst ▸ hP
  have hL := hP'.large
  obtain ⟨hF, hstep, hacc, hconst⟩ := (eval_tableau hS hL hW _).1 h'
  obtain ⟨hrows, hlabT, hcellT⟩ := rows_sound hL hW hF hstep hacc
  have hedge : ∀ a b : Fin G'.1, S' 0 [a, b] ↔ G'.2.getD (a.val * G'.1 + b.val) false = true := by
    intro a b
    simp only [hS'def, List.map_cons, List.map_nil, faginBase, ↓reduceIte]
    rw [faginEdge_relabel G σ, ← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  obtain ⟨y, hy, hlab0, hcell0⟩ := constPart_sound hS hL hW hG'len hedge hP'.co_lt hP'.cap hF _
    hconst
  have hn : 0 < G'.1 := by have := hP'.two_le; omega
  have hpos1 : 0 < G'.1 ^ k1 := pow_pos hn _
  have hok : D.TabOK G'.1 G'.2 y (labF D S') (cellF D S') (G'.1 ^ k1 - 1) (G'.1 ^ k2) :=
    { init_lab := hlab0
      init_cell := hcell0
      step := hrows
      acc_lab := hlabT
      acc_cell := hcellT
      lab_lt := fun t' ht' => (labF_spec hF (lt_of_le_of_lt ht' (Nat.sub_lt hpos1 one_pos))).1
      cell_lt := fun t' ht' s hs j hj =>
        (cellF_spec hF (lt_of_le_of_lt ht' (Nat.sub_lt hpos1 one_pos)) hs hj).1 }
  have hy' : y.length ≤ p.eval (2 * G'.1.size + 1 + 3 * (G'.1 * G'.1)) := by
    have := hy
    change y.length ≤ hornerVal (coeffList p) _ at this
    rwa [hornerVal_coeffList] at this
  obtain ⟨w, hw, hR⟩ := (tabOK_iff V p k1 k2 G'.1 G'.2 hG'len (G'.1 ^ k1 - 1) (G'.1 ^ k2)
    hP'.hT hP'.hH).2 ⟨y, labF D S', cellF D S', hy', hok⟩
  have hx : (bitEncode ((G'.1, G'.2) : ℕ × List Bool)).length =
      2 * G'.1.size + 1 + 3 * (G'.1 * G'.1) := by
    rw [Tableau.length_bitEncode_graph, hG'len]
  have hmem : G' ∈ K := by
    rw [← faginEncodings_bitEncode hG'len]
    refine (hLR _).2 ⟨w, ?_, hR⟩
    rw [hx]; exact hw
  exact hK _ hmem _ (faginIso_symm (faginIso_relabel G σ))

end Large

/-! ### The sentence -/

/-- **Isomorphism-closed NP classes of graphs are existential second-order definable.** Let $K$ be a
class of graphs closed under isomorphism such that the decision problem accepting exactly the bit
strings that decode to a graph $(n, t) \in K$ with $|t| = n^2$ is in NP. Then $K$ is existential
second-order definable: there are a number $k$ of relations, a first-order formula $\varphi$ and a
boolean $e$ such that a graph $(n, t)$ with $|t| = n^2$ belongs to $K$ exactly when either $n > 0$
and some $k$ relations on its vertices, together with its edge relation, make $\varphi$ true, or
$n = 0$ and $e$ is true. -/
theorem faginESODefinable_of_mem_NP (K : Set FaginGraph) (hK : faginIsoClosed K)
    (hNP : faginEncodings K ∈ MetaMathlibExt.ComplexityTheory.NP) : faginESODefinable K := by
  classical
  obtain ⟨p, R, ⟨V₀⟩, hLR⟩ := hNP
  let V : TM2ComputableInPolyTime Verifier.pairEncode (fun b : Bool => [b]) (R ∘ id) :=
    TM2Composition.compComputable ToCanonical.computable V₀
  have hLR' : ∀ x, faginEncodings K x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ (R ∘ id) (x, w) = true := hLR
  obtain ⟨k1, k2, n0, hk1, hk2, hpar⟩ := exists_params p V.time (depth V.tm) (coeffList p)
  have hParams : ∀ n, n0 ≤ n → Params V p k1 k2 n := by
    intro n hn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpar n hn
    exact ⟨h1, hk1, hk2, h2, h3, h4, h5⟩
  set D := machineData V p k1 k2
  refine ⟨D.numRel, toFO [] (.or (.and (atLeast n0) D.tableau) (disj (smallSentences K n0))),
    decide (((0 : ℕ), ([] : List Bool)) ∈ K), fun G hG => ?_⟩
  split_ifs with hpos
  · rw [faginESOSat_toFO]
    simp only [Eval]
    constructor
    · intro hGK
      by_cases hn0 : n0 ≤ G.1
      · obtain ⟨extra, hbeyond, hev⟩ := tableau_of_mem hLR' hG (hParams _ hn0) hGK
          (fun _ => ⟨0, hpos⟩)
        refine ⟨fun j => extra j.val, ?_⟩
        have hfam : (fun j => if h' : j < D.numRel then (fun j : Fin D.numRel => extra j.val)
            ⟨j, h'⟩ else fun _ => False) = extra := by
          funext j
          split_ifs with hj
          · rfl
          · exact (hbeyond j (Nat.le_of_not_lt hj)).symm
        rw [hfam]
        exact Or.inl ⟨(eval_atLeast _ _ _).2 hn0, hev⟩
      · refine ⟨fun _ _ => False, Or.inr ?_⟩
        exact (eval_smallSentences hK n0 hG _ _).2 ⟨by omega, hGK⟩
    · rintro ⟨Rel, h | h⟩
      · obtain ⟨hat, hev⟩ := h
        exact mem_of_tableau hK hLR' (hParams _ ((eval_atLeast _ _ _).1 hat)) _ _ hev
      · exact ((eval_smallSentences hK n0 hG _ _).1 h).2
  · have hG0 : G.1 = 0 := by omega
    have hG2 : G.2 = [] := by
      rw [← List.length_eq_zero_iff, hG, hG0]
    have hGeq : G = ((0 : ℕ), ([] : List Bool)) := Prod.ext hG0 hG2
    rw [hGeq, decide_eq_true_iff]

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
