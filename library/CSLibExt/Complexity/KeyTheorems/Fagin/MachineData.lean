/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.SentenceRows
public import CSLibExt.Computability.Complexity.CookLevin.Hardness

/-!
# The tableau data of an NP verifier

For a polynomial-time machine `V` deciding a relation on pairs of bit strings (read as
`a # y`, as in the Cook–Levin development), `machineData V p k₁ k₂` collects the numeric data of
its Cook–Levin encoding that the tableau sentence uses. `tabOK_iff`: for a graph `(n, t)` with
`|t| = n²`, some certificate of length at most `p(|x|)` is accepted on the canonical encoding `x`
of `(n, t)` iff there is an accepting tableau (`Sentence.Data.TabOK`) with a certificate of that
length, provided the number `T` of steps (the tableau has rows `0, …, T`) covers the time bound
and the stack cap `H` covers the input and `T + 1` steps.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

namespace Sentence

open Turing Cslib.Complexity.CookLevin.Situation Cslib.Complexity.CookLevin.Hardness
  Cslib.Complexity.DenseSAT MetaMathlibExt.BitstringEncoding

/-- **Coefficient list of a polynomial.** For a polynomial $p$ with natural-number coefficients, the
list of its coefficients $p_0, \dots, p_{\deg p}$, lowest degree first. -/
noncomputable def coeffList (p : Polynomial ℕ) : List ℕ :=
  (List.range (p.natDegree + 1)).map p.coeff

/-- **Horner evaluation is the polynomial sum.** For coefficients $c_0, \dots, c_{r-1}$ and a
natural number $x$, Horner evaluation gives $\sum_{i < r} c_i x^i$. -/
theorem hornerVal_eq_sum (cs : List ℕ) (x : ℕ) :
    hornerVal cs x = ∑ i ∈ Finset.range cs.length, cs.getD i 0 * x ^ i := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [hornerVal, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem hornerVal_coeffList (p : Polynomial ℕ) (x : ℕ) : hornerVal (coeffList p) x = p.eval x := by
  rw [hornerVal_eq_sum, Polynomial.eval_eq_sum_range, coeffList, List.length_map,
    List.length_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.1 hi)]
  rfl

variable {fv : List Bool × List Bool → Bool}
  (V : TM2ComputableInPolyTime Verifier.pairEncode (fun b : Bool => [b]) fv)

/-- **Tableau data of a verifier machine.** For a polynomial-time machine $V$ deciding a relation on
pairs of bit strings, a polynomial $p$ and digit counts $k_1$, $k_2$: the situation tables of the
Cook–Levin encoding of $V$ in which the accept symbol is effective, the numbers of its input and
output stacks, the codes of its initial and halting label/state pairs, of its input symbols (the
bits of the first component, the separator and the certificate bits) and of the accept symbol, the
coefficients of $p$, and $k_1$, $k_2$. -/
noncomputable def machineData (p : Polynomial ℕ) (k1 k2 : ℕ) : Data where
  A0 := (vE V).A0
  KK := (vE V).KK
  g := (vE V).g
  N := (vE V).N
  d := depth V.tm
  la := (vE V).la
  wa := (vE V).wa
  na := (vE V).na
  pl := (vE V).pl
  cn := (vE V).cn
  pu := (vE V).pu
  sIn := (vE V).kc V.tm.k₀
  sOut := (vE V).kc V.tm.k₁
  uInit := (vE V).lc (some V.tm.main, V.tm.initialState)
  uAcc := (vE V).lc (none, V.tm.initialState)
  cAcc := (vE V).enc V.tm.k₁ (vacc V)
  cBit := fun b => (vE V).enc V.tm.k₀ (vι V (veqv.invFun b))
  cSep := (vE V).enc V.tm.k₀ (vsep V)
  cY := fun b => (vE V).enc V.tm.k₀ (vY V b)
  coeffs := coeffList p
  k1 := k1
  k2 := k2

theorem machineData_wf (p : Polynomial ℕ) (k1 k2 : ℕ) : WF (machineData V p k1 k2) where
  la_lt i _ := (vE V).la_lt i
  wa_lt i _ s _ r _ := (vE V).wa_lt i s r
  na_lt i _ := (vE V).na_lt i
  pl_le i _ s _ := (vE V).pl_le i s
  pu_lt i _ s _ r hr := (vE V).pu_lt i s r hr
  g_pos := (vE V).g_pos
  uInit_lt := (vE V).lc_lt _
  uAcc_lt := (vE V).lc_lt _
  cAcc_lt := (vE V).enc_lt _ _ (encX_acc _ _)
  cBit_lt _ := (vE V).enc_lt _ _ ((vE V).input_mem _)
  cSep_lt := (vE V).enc_lt _ _ ((vE V).input_mem _)
  cY_lt _ := (vE V).enc_lt _ _ ((vE V).input_mem _)
  cY_pos b := by
    obtain ⟨i, hi⟩ := (vE V).input_mem (vY V b)
    change 0 < (vE V).enc V.tm.k₀ (vY V b)
    rw [← hi, (vE V).enc_dec]
    omega
  cY_ne := by
    intro h
    obtain ⟨i, hi⟩ := (vE V).input_mem (vY V false)
    obtain ⟨j, hj⟩ := (vE V).input_mem (vY V true)
    change (vE V).enc V.tm.k₀ (vY V false) = (vE V).enc V.tm.k₀ (vY V true) at h
    rw [← hi, ← hj, (vE V).enc_dec, (vE V).enc_dec] at h
    obtain rfl : i = j := Fin.ext (by omega)
    have hf : vY V false = vY V true := hi.symm.trans hj
    unfold vY at hf
    simp at hf
  sIn_lt := (vE V).kc_lt _
  sOut_lt := (vE V).kc_lt _

/-- Entries of an input `x # y` read through a symbol code. -/
private theorem elim_getElem?_input {α β : Type*} (f : Bool → α) (g : α → β) (sep : β)
    (h : Bool → β) (enc : β → ℕ) (x y : List Bool) (j : ℕ) :
    (((x.map f).map g ++ [sep] ++ y.map h)[j]?).elim 0 enc =
      if j < x.length then enc (g (f ((x[j]?).getD false)))
      else if j = x.length then enc sep
      else (y[j - x.length - 1]?).elim 0 fun b => enc (h b) := by
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem h1]
    rfl
  · subst h2
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map]
    simp only [List.length_append, List.length_map, List.length_singleton]
    rw [show j - (x.length + 1) = j - x.length - 1 by omega]
    cases y[j - x.length - 1]? <;> rfl

/-- The input of `V` on the canonical encoding of the graph `(n, t)` and the certificate `y`. -/
private noncomputable def graphInput (n : ℕ) (t y : List Bool) : List (V.tm.Γ V.tm.k₀) :=
  ((bitEncode ((n, t) : ℕ × List Bool)).map veqv.invFun).map (vι V) ++ [vsep V] ++ y.map (vY V)

private theorem length_graphInput (n : ℕ) (t y : List Bool) :
    (graphInput V n t y).length = 2 * n.size + 1 + 3 * t.length + 1 + y.length := by
  have h : (((bitEncode ((n, t) : ℕ × List Bool)).map veqv.invFun).map (vι V)).length =
      2 * n.size + 1 + 3 * t.length :=
    ((List.length_map _).trans (List.length_map _)).trans (Tableau.length_bitEncode_graph n t)
  rw [graphInput, List.length_append, List.length_append, h, List.length_singleton,
    List.length_map]

/-- The first row of a tableau holds the codes of the initial configuration on the input. -/
private theorem cell_initList_graphInput (p : Polynomial ℕ) (k1 k2 n : ℕ) (t y : List Bool)
    (k : ℕ) (hk : k < (vE V).KK) (j : ℕ) :
    (vE V).cell (initList V.tm (graphInput V n t y)) k j =
      if k = (machineData V p k1 k2).sIn then (machineData V p k1 k2).inRow n t y j else 0 := by
  rw [Tableau.cell_initList (vE V) _ k j hk]
  refine if_congr Iff.rfl ?_ rfl
  rw [graphInput, elim_getElem?_input, Tableau.length_bitEncode_graph,
    Tableau.getElem?_bitEncode_graph]
  rfl

/-- **Acceptance as an accepting tableau.** Let $V$ be a polynomial-time machine computing a
relation on pairs of bit strings, with time bound $q$, let $p$ be a polynomial, $(n, t)$ a graph
with $|t| = n^2$, $b$ the number of binary digits of $n$, and $X = 2b + 1 + 3n^2$ the length of the
canonical encoding $x$ of $(n, t)$. Suppose $q(X + 1 + p(X)) \le T$ and
$X + 1 + p(X) + (T + 1) d + 1 \le H$, where $d$ is the window depth of $V$. Then some certificate
$y$ with $|y| \le p(X)$ makes $V$ accept $(x, y)$ if and only if, for some certificate $y$ with
$|y| \le p(X)$, the tableau data of $V$ has an accepting tableau with $T + 1$ rows and stack cap $H$
for $(n, t)$ and $y$. -/
theorem tabOK_iff (p : Polynomial ℕ) (k1 k2 : ℕ) (n : ℕ) (t : List Bool) (ht : t.length = n * n)
    (T H : ℕ)
    (hT : V.time.eval
      (2 * n.size + 1 + 3 * (n * n) + 1 + p.eval (2 * n.size + 1 + 3 * (n * n))) ≤ T)
    (hH : 2 * n.size + 1 + 3 * (n * n) + 1 + p.eval (2 * n.size + 1 + 3 * (n * n)) +
      (T + 1) * depth V.tm + 1 ≤ H) :
    (∃ y : List Bool, y.length ≤ p.eval (2 * n.size + 1 + 3 * (n * n)) ∧
        fv (bitEncode ((n, t) : ℕ × List Bool), y) = true) ↔
      ∃ (y : List Bool) (lab : ℕ → ℕ) (cell : ℕ → ℕ → ℕ → ℕ),
        y.length ≤ p.eval (2 * n.size + 1 + 3 * (n * n)) ∧
        (machineData V p k1 k2).TabOK n t y lab cell T H := by
  have hH' : ∀ y : List Bool, y.length ≤ p.eval (2 * n.size + 1 + 3 * (n * n)) →
      (graphInput V n t y).length + (T + 1) * depth V.tm + 1 ≤ H := by
    intro y hy
    rw [length_graphInput, ht]
    generalize (T + 1) * depth V.tm = Q at hH ⊢
    omega
  have hacc : ∀ y : List Bool, y.length ≤ p.eval (2 * n.size + 1 + 3 * (n * n)) →
      (Accepts V.tm (runI V.tm (initList V.tm (graphInput V n t y)) T) (vacc V) ↔
        fv (bitEncode ((n, t) : ℕ × List Bool), y) = true) := by
    intro y hy
    have hTy :
        V.time.eval ((bitEncode ((n, t) : ℕ × List Bool)).length + 1 + y.length) ≤ T := by
      rw [Tableau.length_bitEncode_graph, ht]
      exact (MetaMathlibExt.TM2Composition.eval_mono _ (by omega)).trans hT
    rw [graphInput, v_run V _ y hTy, accepts_haltList]
    simp [vacc]
  have hH0 : 0 < H := by
    generalize (T + 1) * depth V.tm = Q at hH
    omega
  constructor
  · rintro ⟨y, hy, hfv⟩
    have hA := (hacc y hy).2 hfv
    rw [Tableau.accepts_iff_codes (vE V) _ _ _ (encX_acc _ _)] at hA
    refine ⟨y, fun t' => (vE V).code (runI V.tm (initList V.tm (graphInput V n t y)) t'),
      fun t' => (vE V).cell (runI V.tm (initList V.tm (graphInput V n t y)) t'), hy, ?_⟩
    exact
      { init_lab := Tableau.code_initList (vE V) _
        init_cell := fun k hk j _ => cell_initList_graphInput V p k1 k2 n t y k hk j
        step := fun t' ht' => Tableau.tableau_complete (vE V) _ (hH' y hy) t' ht'
        acc_lab := hA.1
        acc_cell := hA.2
        lab_lt := fun t' _ => Tableau.code_lt (vE V) _
        cell_lt := fun t' _ k hk j _ =>
          lt_of_le_of_lt (Tableau.cell_run_le (vE V) _ t' k j hk) ((vE V).sz_lt_g _) }
  · rintro ⟨y, lab, cell, hy, hok⟩
    refine ⟨y, hy, (hacc y hy).1 ?_⟩
    obtain ⟨h1, h2⟩ := Tableau.tableau_sound (vE V) _ (hH' y hy) lab cell
      (hok.init_lab.trans (Tableau.code_initList (vE V) _).symm)
      (fun k hk j hj => (hok.init_cell k hk j hj).trans
        (cell_initList_graphInput V p k1 k2 n t y k hk j).symm)
      hok.step T le_rfl
    rw [Tableau.accepts_iff_codes (vE V) _ _ _ (encX_acc _ _)]
    exact ⟨h1.symm.trans hok.acc_lab,
      (h2 _ ((vE V).kc_lt _) 0 hH0).symm.trans hok.acc_cell⟩

end Sentence

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
