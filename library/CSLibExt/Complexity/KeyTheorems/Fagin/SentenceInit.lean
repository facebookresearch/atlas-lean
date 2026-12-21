/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.SentenceRows

/-!
# Semantics of the tableau sentence: the first row

Under the standard interpretation, the constants `last`, `top`, `Base`, `X`, `Q` of the tableau
sentence are the greatest vertex, the top bit of `n`, `2 · size n + 1`, the length
`2 · size n + 1 + 3 n²` of the canonical encoding of the graph, and `X + p(X)`; and the first-row
constraints say that the input stack holds that encoding, the separator and at most `p(X)`
certificate bits (`Data.inRow`), every other stack is empty, and the label/state code is the
initial one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

namespace Sentence

open NFO Arith Data

section NameLemmas

variable {α : Type*} (D : Data) (ρ : ℕ → α)

theorem nb_end_le {i j : ℕ} (h : i < j) :
    2 * D.k1 + i * D.k2 + D.k2 ≤ 2 * D.k1 + j * D.k2 := by
  have := Nat.mul_le_mul_right D.k2 (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  omega

theorem map_nb_upds_nb {i j : ℕ} (h : i ≠ j) (v : List α) :
    (D.nb i).map (upds ρ (D.nb j) v) = (D.nb i).map ρ := by
  unfold Data.nb
  apply map_blk_upds_out
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := nb_end_le D h; omega
  · have := nb_end_le D h; omega

theorem map_nb_upds_self (j : ℕ) {v : List α} (hv : v.length = D.k2) :
    (D.nb j).map (upds ρ (D.nb j) v) = v := by
  unfold Data.nb; exact map_blk_upds_self ρ _ _ hv

theorem map_nb_upds_τ (j : ℕ) (v : List α) : (D.nb j).map (upds ρ D.τ v) = (D.nb j).map ρ := by
  unfold Data.nb Data.τ; apply map_blk_upds_out; omega

theorem map_τ_upds_nb (j : ℕ) (v : List α) : D.τ.map (upds ρ (D.nb j) v) = D.τ.map ρ := by
  unfold Data.nb Data.τ; apply map_blk_upds_out; omega

theorem map_τ_upds_self {v : List α} (hv : v.length = D.k1) : D.τ.map (upds ρ D.τ v) = v := by
  unfold Data.τ; exact map_blk_upds_self ρ _ _ hv

theorem upds_τ_vv (i : ℕ) (v : List α) : upds ρ D.τ v (D.vv i) = ρ (D.vv i) := by
  unfold Data.τ Data.vv Data.vb; exact upds_blk_out ρ v (by omega)

theorem upds_nb_vv {j : ℕ} (hj : j < 16) (i : ℕ) (v : List α) :
    upds ρ (D.nb j) v (D.vv i) = ρ (D.vv i) := by
  have := nb_end_le D hj
  unfold Data.nb Data.vv Data.vb; exact upds_blk_out ρ v (by omega)

theorem map_nb_update_vv {j : ℕ} (hj : j < 16) (i : ℕ) (a : α) :
    (D.nb j).map (Function.update ρ (D.vv i) a) = (D.nb j).map ρ := by
  have := nb_end_le D hj
  apply List.map_congr_left
  intro y hy
  unfold Data.nb at hy; rw [mem_blk] at hy
  exact Function.update_of_ne (by unfold Data.vv Data.vb; omega) _ _

theorem map_τ_update_vv (i : ℕ) (a : α) :
    D.τ.map (Function.update ρ (D.vv i) a) = D.τ.map ρ := by
  apply List.map_congr_left
  intro y hy
  unfold Data.τ at hy; rw [mem_blk] at hy
  exact Function.update_of_ne (by unfold Data.vv Data.vb; omega) _ _

theorem update_vv_ne {i j : ℕ} (h : i ≠ j) (a : α) :
    Function.update ρ (D.vv i) a (D.vv j) = ρ (D.vv j) :=
  Function.update_of_ne (by unfold Data.vv; omega) _ _

theorem map_upds_blk_lt {xs : List ℕ} {b m : ℕ} (h : ∀ x ∈ xs, x < b) (v : List α) :
    xs.map (upds ρ (blk b m) v) = xs.map ρ :=
  List.map_congr_left fun x hx => upds_blk_out ρ v (Or.inl (h x hx))

theorem names_nb {j : ℕ} (hj : j < 16) : Names (D.nb j) D.fr := by
  have := nb_end_le D hj
  unfold Data.nb; exact names_blk (by unfold Data.fr Data.vb; omega)

theorem names_nb2 {i j : ℕ} (hi : i < 16) (hj : j < 16) (h : i ≠ j) :
    Names (D.nb i ++ D.nb j) D.fr := by
  have h1 := nb_end_le D hi
  have h2 := nb_end_le D hj
  unfold Data.nb
  refine names_blk2 (by unfold Data.fr Data.vb; omega) (by unfold Data.fr Data.vb; omega) ?_
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := nb_end_le D h; omega
  · have := nb_end_le D h; omega

theorem names_τ : Names D.τ D.fr := by
  unfold Data.τ; exact names_blk (by unfold Data.fr Data.vb; omega)

theorem vv_lt_fr {i : ℕ} (hi : i < 8) : D.vv i < D.fr := by
  unfold Data.vv Data.fr; omega

theorem nb_ne_nil (hk : 0 < D.k2) (j : ℕ) : D.nb j ≠ [] := blk_ne_nil hk

theorem length_nb (j : ℕ) : (D.nb j).length = D.k2 := length_blk _ _

theorem eval_exs_nb {S : ℕ → List α → Prop} (j : ℕ) (φ : NFO) :
    Eval S (exs (D.nb j) φ) ρ ↔ ∃ v : List α, v.length = D.k2 ∧ Eval S φ (upds ρ (D.nb j) v) := by
  unfold Data.nb; exact eval_exs_blk _ _ _ _

theorem eval_alls_nb {S : ℕ → List α → Prop} (j : ℕ) (φ : NFO) :
    Eval S (alls (D.nb j) φ) ρ ↔ ∀ v : List α, v.length = D.k2 → Eval S φ (upds ρ (D.nb j) v) := by
  unfold Data.nb; exact eval_alls_blk _ _ _ _

theorem eval_alls_τ {S : ℕ → List α → Prop} (φ : NFO) :
    Eval S (alls D.τ φ) ρ ↔ ∀ v : List α, v.length = D.k1 → Eval S φ (upds ρ D.τ v) := by
  unfold Data.τ; exact eval_alls_blk _ _ _ _

theorem eval_conj_cons {S : ℕ → List α → Prop} (φ : NFO) (l : List NFO) :
    Eval S (conj (φ :: l)) ρ ↔ Eval S φ ρ ∧ Eval S (conj l) ρ := Iff.rfl

theorem eval_conj_nil {S : ℕ → List α → Prop} : Eval S (conj []) ρ ↔ True :=
  iff_true_intro (eval_tt ρ)

theorem eval_inCell {S : ℕ → List α → Prop} (c : ℕ) :
    Eval S (D.inCell c) ρ ↔ S (D.cellS D.sIn c) (D.τ.map ρ ++ (D.nb 0).map ρ) := by
  simp only [Data.inCell, Data.ι, eval_cellAt]

end NameLemmas

/-- **Simplifying name updates in the tableau sentence.** Rewrites the value of each name of the
tableau sentence under updates of other names to its value before the updates. -/
syntax "names_simp" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| names_simp $[$loc]?) =>
    `(tactic| simp (disch := omega) only [map_nb_upds_nb, map_nb_upds_self, map_nb_upds_τ,
      map_τ_upds_nb, map_τ_upds_self, upds_τ_vv, upds_nb_vv, map_nb_update_vv, map_τ_update_vv,
      update_vv_ne, Function.update_self, List.map_append] $[$loc]?)

variable {n : ℕ} {D : Data} {S : ℕ → List (Fin n) → Prop}

/-! ### The constants -/

theorem eval_topBit (hS : Std D S) (ρ : ℕ → Fin n) :
    Eval S D.topBit ρ ↔ ((ρ (D.vv 1)).val + 1).testBit (ρ (D.vv 0)).val ∧
      ∀ a : Fin n, ρ (D.vv 0) < a → ¬ ((ρ (D.vv 1)).val + 1).testBit a.val := by
  simp (disch := omega) only [Data.topBit, Data.vlast, Data.vtop, Data.vi, Eval, eval_all,
    eval_imp, List.map_cons, List.map_nil, hS.cnt, hS.lt, Function.update_self, update_vv_ne]

theorem eval_baseDef (hS : Std D S) (hL : Large D (n := n)) (ρ : ℕ → Fin n) :
    Eval S D.baseDef ρ ↔ tval n ((D.nb 6).map ρ) = 2 * (ρ (D.vv 0)).val + 3 := by
  have hk : 0 < D.k2 := by have := hL.k2_ge; omega
  simp only [Data.baseDef, Data.Bs, Data.vtop, eval_exs_nb, eval_conj_cons, eval_conj_nil,
    and_true]
  have hE := fun ρ' : ℕ → Fin n => eval_tEmb (S := S) hS.lt (names_nb D (j := 7) (by norm_num))
    (vv_lt_fr D (i := 0) (by norm_num)) (nb_ne_nil D hk 7) ρ'
  have hA := fun ρ' : ℕ → Fin n => eval_add3 hS (length_nb D 7) (length_nb D 7) (length_nb D 8) ρ'
  have hC := fun ρ' : ℕ → Fin n => eval_tAddConst (S := S) hS.lt 3
    (names_nb2 D (i := 8) (j := 6) (by norm_num) (by norm_num) (by norm_num))
    (by rw [length_nb, length_nb]) ρ'
  constructor
  · rintro ⟨v7, hv7, v8, hv8, h1, h2, h3⟩
    rw [hE] at h1; rw [hA] at h2; rw [hC] at h3
    names_simp at h1 h2 h3
    omega
  · intro h
    have hb := tval_lt (n := n) (v := (D.nb 6).map ρ) (by rw [List.length_map, length_nb])
    have e7 : (ρ (D.vv 0)).val < n ^ D.k2 := by omega
    have e8 : 2 * (ρ (D.vv 0)).val < n ^ D.k2 := by omega
    have l7 := length_tup (n := n) e7
    have l8 := length_tup (n := n) e8
    refine ⟨_, l7, _, l8, ?_, ?_, ?_⟩
    · rw [hE]; names_simp; exact tval_tup e7
    · rw [hA]; names_simp; rw [tval_tup e7, tval_tup e8]; omega
    · rw [hC]; names_simp; rw [tval_tup e8]; omega

theorem eval_xDef (hS : Std D S) (hL : Large D (n := n)) (ρ : ℕ → Fin n) :
    Eval S D.xDef ρ ↔ tval n ((D.nb 4).map ρ) = tval n ((D.nb 6).map ρ) + 3 * (n * n) := by
  have hn := hL.two_le
  have hk := hL.k2_ge
  simp only [Data.xDef, Data.Bs, Data.X, eval_exs_nb, eval_conj_cons, eval_conj_nil, and_true]
  have hP := fun ρ' : ℕ → Fin n => eval_tPow (S := S) (j := 2) hS.lt hn
    (names_nb D (j := 7) (by norm_num)) (by rw [length_nb]; omega) ρ'
  have hA1 := fun ρ' : ℕ → Fin n => eval_add3 hS (length_nb D 7) (length_nb D 7) (length_nb D 8) ρ'
  have hA2 := fun ρ' : ℕ → Fin n => eval_add3 hS (length_nb D 8) (length_nb D 7) (length_nb D 9) ρ'
  have hA3 := fun ρ' : ℕ → Fin n => eval_add3 hS (length_nb D 6) (length_nb D 9) (length_nb D 4) ρ'
  constructor
  · rintro ⟨v7, hv7, v8, hv8, v9, hv9, h1, h2, h3, h4⟩
    rw [hP] at h1; rw [hA1] at h2; rw [hA2] at h3; rw [hA3] at h4
    names_simp at h1 h2 h3 h4
    rw [sq] at h1
    omega
  · intro h
    have hb := tval_lt (n := n) (v := (D.nb 4).map ρ) (by rw [List.length_map, length_nb])
    have e7 : n * n < n ^ D.k2 := by omega
    have e8 : 2 * (n * n) < n ^ D.k2 := by omega
    have e9 : 3 * (n * n) < n ^ D.k2 := by omega
    have l7 := length_tup (n := n) e7
    have l8 := length_tup (n := n) e8
    have l9 := length_tup (n := n) e9
    refine ⟨_, l7, _, l8, _, l9, ?_, ?_, ?_, ?_⟩
    · rw [hP]; names_simp; rw [tval_tup e7, sq]
    · rw [hA1]; names_simp; rw [tval_tup e7, tval_tup e8]; omega
    · rw [hA2]; names_simp; rw [tval_tup e7, tval_tup e8, tval_tup e9]; omega
    · rw [hA3]; names_simp; rw [tval_tup e9]; omega

/-- **Horner's rule in the sentence.** Under the standard interpretation and the size assumptions,
for coefficients below $n$, tuples of variables $\bar x$ and $\bar o$ of length $k_2$ with the
variables of $\bar x$ below $f$ and those of $\bar o$ distinct and below $f$, and every assignment:
if the Horner formula of the coefficients holds, the base-$n$ value of $\bar o$ is the Horner value
of the coefficients at the value of $\bar x$; and if the value of $\bar x$ is at least $1$ and the
value of $\bar o$ is that Horner value, the Horner formula holds. -/
theorem eval_horner (hS : Std D S) (hL : Large D (n := n)) (cs : List ℕ)
    (hco : ∀ c ∈ cs, c < n) :
    ∀ (xs out : List ℕ) (f : ℕ), xs.length = D.k2 → out.length = D.k2 → (∀ x ∈ xs, x < f) →
      Names out f → ∀ ρ : ℕ → Fin n,
      (Eval S (horner D.k2 xs out cs f) ρ →
        tval n (out.map ρ) = hornerVal cs (tval n (xs.map ρ))) ∧
      (1 ≤ tval n (xs.map ρ) → tval n (out.map ρ) = hornerVal cs (tval n (xs.map ρ)) →
        Eval S (horner D.k2 xs out cs f) ρ) := by
  induction cs with
  | nil =>
    intro xs out f _ _ _ hof ρ
    rw [horner, eval_tZero hS.lt hof, hornerVal]
    exact ⟨id, fun _ h => h⟩
  | cons c cs ih =>
    intro xs out f hxs hout hxf hof ρ
    have hc : c < n := hco c List.mem_cons_self
    specialize ih (fun c' hc' => hco c' (List.mem_cons_of_mem _ hc'))
    have hk : 0 < D.k2 := by have := hL.k2_ge; omega
    have hxsm : ∀ (ρ' : ℕ → Fin n) (b m : ℕ) (v : List (Fin n)), f ≤ b →
        xs.map (upds ρ' (blk b m) v) = xs.map ρ' :=
      fun ρ' b m v hb => map_upds_blk_lt ρ' (fun x hx => by have := hxf x hx; omega) v
    have houtm : ∀ (ρ' : ℕ → Fin n) (b m : ℕ) (v : List (Fin n)), f ≤ b →
        out.map (upds ρ' (blk b m) v) = out.map ρ' :=
      fun ρ' b m v hb => map_upds_blk_lt ρ' (fun x hx => by have := hof.2 x hx; omega) v
    have hnz : Names (blk f D.k2) (f + 3 * D.k2) := names_blk (by omega)
    have hnc : Names (blk (f + 2 * D.k2) D.k2) (f + 3 * D.k2) := names_blk (by omega)
    have hxf' : ∀ x ∈ xs, x < f + 3 * D.k2 := fun x hx => by have := hxf x hx; omega
    have hR := fun ρ' : ℕ → Fin n => ih xs (blk f D.k2) (f + 3 * D.k2) hxs (length_blk _ _) hxf'
      hnz ρ'
    have hM := fun ρ' : ℕ → Fin n => eval_mul3 hS (length_blk f D.k2) hxs
      (length_blk (f + D.k2) D.k2) ρ'
    have hT := fun ρ' : ℕ → Fin n => eval_tConst (S := S) hS.lt hc hnc (blk_ne_nil hk) ρ'
    have hA := fun ρ' : ℕ → Fin n => eval_add3 hS (length_blk (f + D.k2) D.k2)
      (length_blk (f + 2 * D.k2) D.k2) hout ρ'
    simp only [horner, eval_exs_blk, eval_conj_cons, eval_conj_nil, and_true]
    constructor
    · rintro ⟨vz, hz, vw, hw, vc, hc', h1, h2, h3, h4⟩
      have e1 := (hR _).1 h1
      rw [hM] at h2; rw [hT] at h3; rw [hA] at h4
      simp (disch := omega) only [hxsm, houtm, map_blk_upds_out, map_blk_upds_self] at e1 h2 h3 h4
      rw [hornerVal, ← h4, ← h2, h3, e1]
      ring
    · intro hx1 he
      have hb := tval_lt (n := n) (v := out.map ρ) (by rw [List.length_map, hout])
      rw [hornerVal] at he
      have hc1 := Nat.mul_comm (hornerVal cs (tval n (xs.map ρ))) (tval n (xs.map ρ))
      have hPx : hornerVal cs (tval n (xs.map ρ)) ≤
          hornerVal cs (tval n (xs.map ρ)) * tval n (xs.map ρ) := Nat.le_mul_of_pos_right _ hx1
      have e1 : hornerVal cs (tval n (xs.map ρ)) * tval n (xs.map ρ) < n ^ D.k2 := by omega
      have e0 : hornerVal cs (tval n (xs.map ρ)) < n ^ D.k2 := by omega
      have ec : c < n ^ D.k2 := lt_pow_of_lt hL (by omega) hc
      have l0 := length_tup (n := n) e0
      have l1 := length_tup (n := n) e1
      have lc := length_tup (n := n) ec
      refine ⟨_, l0, _, l1, _, lc, ?_, ?_, ?_, ?_⟩
      · refine (hR _).2 ?_ ?_
        · simp (disch := omega) only [hxsm]; exact hx1
        · simp (disch := omega) only [hxsm, map_blk_upds_out, map_blk_upds_self]
          rw [tval_tup e0]
      · rw [hM]; simp (disch := omega) only [hxsm, map_blk_upds_out, map_blk_upds_self]
        rw [tval_tup e0, tval_tup e1]
      · rw [hT]; simp (disch := omega) only [map_blk_upds_self]
        rw [tval_tup ec]
      · rw [hA]; simp (disch := omega) only [houtm, map_blk_upds_out, map_blk_upds_self]
        rw [tval_tup e1, tval_tup ec, he]
        ring

theorem eval_qDef (hS : Std D S) (hL : Large D (n := n)) (hco : ∀ c ∈ D.coeffs, c < n)
    (ρ : ℕ → Fin n) :
    (Eval S D.qDef ρ → tval n ((D.nb 5).map ρ) =
      tval n ((D.nb 4).map ρ) + hornerVal D.coeffs (tval n ((D.nb 4).map ρ))) ∧
    (1 ≤ tval n ((D.nb 4).map ρ) → tval n ((D.nb 5).map ρ) =
      tval n ((D.nb 4).map ρ) + hornerVal D.coeffs (tval n ((D.nb 4).map ρ)) →
      Eval S D.qDef ρ) := by
  have hH := fun ρ' : ℕ → Fin n => eval_horner hS hL D.coeffs hco (D.nb 4) (D.nb 7) D.fr
    (length_nb D 4) (length_nb D 7) (names_nb D (j := 4) (by norm_num)).2
    (names_nb D (j := 7) (by norm_num)) ρ'
  have hA := fun ρ' : ℕ → Fin n => eval_add3 hS (length_nb D 4) (length_nb D 7) (length_nb D 5) ρ'
  simp only [Data.qDef, Data.X, Data.Q, eval_exs_nb, Eval]
  constructor
  · rintro ⟨v7, hv7, h1, h2⟩
    have e := (hH _).1 h1
    rw [hA] at h2
    names_simp at e h2
    omega
  · intro hx he
    have hb := tval_lt (n := n) (v := (D.nb 5).map ρ) (by rw [List.length_map, length_nb])
    have e : hornerVal D.coeffs (tval n ((D.nb 4).map ρ)) < n ^ D.k2 := by omega
    have l := length_tup (n := n) e
    refine ⟨_, l, (hH _).2 ?_ ?_, ?_⟩
    · names_simp; exact hx
    · names_simp; rw [tval_tup e]
    · rw [hA]; names_simp; rw [tval_tup e]; omega


/-! ### The first-row constraints -/

theorem eval_leV (hS : Std D S) (x y : ℕ) (ρ : ℕ → Fin n) :
    Eval S (leV x y) ρ ↔ ρ x ≤ ρ y := by
  simp only [leV, Eval, List.map_cons, List.map_nil, hS.lt]
  exact le_iff_eq_or_lt.symm

theorem eval_g1 (hS : Std D S) (hL : Large D (n := n)) (ρ : ℕ → Fin n) :
    Eval S (exs (D.nb 7) (.and (tEmb ltS (D.nb 7) (D.vv 2) D.fr) (add3 (D.nb 7) (D.nb 7) (D.nb 0))))
      ρ ↔ tval n ((D.nb 0).map ρ) = 2 * (ρ (D.vv 2)).val := by
  have hk : 0 < D.k2 := by have := hL.k2_ge; omega
  have hE := fun ρ' : ℕ → Fin n => eval_tEmb (S := S) hS.lt (names_nb D (j := 7) (by norm_num))
    (vv_lt_fr D (i := 2) (by norm_num)) (nb_ne_nil D hk 7) ρ'
  have hA := fun ρ' : ℕ → Fin n => eval_add3 hS (length_nb D 7) (length_nb D 7) (length_nb D 0) ρ'
  rw [eval_exs_nb]
  simp only [Eval]
  constructor
  · rintro ⟨v7, hv7, h1, h2⟩
    rw [hE] at h1; rw [hA] at h2
    names_simp at h1 h2
    omega
  · intro h
    have e : (ρ (D.vv 2)).val < n ^ D.k2 := lt_pow_of_lt hL (by omega) (ρ (D.vv 2)).isLt
    have l := length_tup (n := n) e
    refine ⟨_, l, ?_, ?_⟩
    · rw [hE]; names_simp; exact tval_tup e
    · rw [hA]; names_simp; rw [tval_tup e]; omega

theorem eval_g2 (hS : Std D S) (hL : Large D (n := n)) (ρ : ℕ → Fin n) :
    Eval S (exs (D.nb 7) (exs (D.nb 8) (conj [tEmb ltS (D.nb 7) (D.vv 2) D.fr,
      add3 (D.nb 7) (D.nb 7) (D.nb 8), tAddConst ltS 1 (D.nb 8) (D.nb 0) D.fr]))) ρ ↔
      tval n ((D.nb 0).map ρ) = 2 * (ρ (D.vv 2)).val + 1 := by
  have hk : 0 < D.k2 := by have := hL.k2_ge; omega
  have hE := fun ρ' : ℕ → Fin n => eval_tEmb (S := S) hS.lt (names_nb D (j := 7) (by norm_num))
    (vv_lt_fr D (i := 2) (by norm_num)) (nb_ne_nil D hk 7) ρ'
  have hA := fun ρ' : ℕ → Fin n => eval_add3 hS (length_nb D 7) (length_nb D 7) (length_nb D 8) ρ'
  have hC := fun ρ' : ℕ → Fin n => eval_tAddConst (S := S) hS.lt 1
    (names_nb2 D (i := 8) (j := 0) (by norm_num) (by norm_num) (by norm_num))
    (by rw [length_nb, length_nb]) ρ'
  simp only [eval_exs_nb, eval_conj_cons, eval_conj_nil, and_true]
  constructor
  · rintro ⟨v7, hv7, v8, hv8, h1, h2, h3⟩
    rw [hE] at h1; rw [hA] at h2; rw [hC] at h3
    names_simp at h1 h2 h3
    omega
  · intro h
    have hb := tval_lt (n := n) (v := (D.nb 0).map ρ) (by rw [List.length_map, length_nb])
    have e7 : (ρ (D.vv 2)).val < n ^ D.k2 := by omega
    have e8 : 2 * (ρ (D.vv 2)).val < n ^ D.k2 := by omega
    have l7 := length_tup (n := n) e7
    have l8 := length_tup (n := n) e8
    refine ⟨_, l7, _, l8, ?_, ?_, ?_⟩
    · rw [hE]; names_simp; exact tval_tup e7
    · rw [hA]; names_simp; rw [tval_tup e7, tval_tup e8]; omega
    · rw [hC]; names_simp; rw [tval_tup e8]; omega

theorem eval_blockPos (hS : Std D S) (hL : Large D (n := n)) (r : ℕ) (ρ : ℕ → Fin n) :
    Eval S (D.blockPos r) ρ ↔ tval n ((D.nb 0).map ρ) =
      tval n ((D.nb 6).map ρ) + 3 * ((ρ (D.vv 3)).val * n + (ρ (D.vv 4)).val) + r := by
  have hk := hL.k2_ge
  have hE := fun ρ' : ℕ → Fin n => eval_tEmb2 (S := S) hS.lt (names_nb D (j := 7) (by norm_num))
    (vv_lt_fr D (i := 3) (by norm_num)) (vv_lt_fr D (i := 4) (by norm_num))
    (by rw [length_nb]; omega) ρ'
  have hA1 := fun ρ' : ℕ → Fin n => eval_add3 hS (length_nb D 7) (length_nb D 7) (length_nb D 8) ρ'
  have hA2 := fun ρ' : ℕ → Fin n => eval_add3 hS (length_nb D 8) (length_nb D 7) (length_nb D 9) ρ'
  have hA3 := fun ρ' : ℕ → Fin n => eval_add3 hS (length_nb D 6) (length_nb D 9) (length_nb D 10) ρ'
  have hC := fun ρ' : ℕ → Fin n => eval_tAddConst (S := S) hS.lt r
    (names_nb2 D (i := 10) (j := 0) (by norm_num) (by norm_num) (by norm_num))
    (by rw [length_nb, length_nb]) ρ'
  simp only [Data.blockPos, Data.va, Data.vbb, Data.Bs, Data.ι, eval_exs_nb, eval_conj_cons,
    eval_conj_nil, and_true]
  constructor
  · rintro ⟨v7, hv7, v8, hv8, v9, hv9, v10, hv10, h1, h2, h3, h4, h5⟩
    rw [hE] at h1; rw [hA1] at h2; rw [hA2] at h3; rw [hA3] at h4; rw [hC] at h5
    names_simp at h1 h2 h3 h4 h5
    omega
  · intro h
    have hb := tval_lt (n := n) (v := (D.nb 0).map ρ) (by rw [List.length_map, length_nb])
    have e7 : (ρ (D.vv 3)).val * n + (ρ (D.vv 4)).val < n ^ D.k2 := by omega
    have e8 : 2 * ((ρ (D.vv 3)).val * n + (ρ (D.vv 4)).val) < n ^ D.k2 := by omega
    have e9 : 3 * ((ρ (D.vv 3)).val * n + (ρ (D.vv 4)).val) < n ^ D.k2 := by omega
    have e10 : tval n ((D.nb 6).map ρ) + 3 * ((ρ (D.vv 3)).val * n + (ρ (D.vv 4)).val) <
      n ^ D.k2 := by omega
    have l7 := length_tup (n := n) e7
    have l8 := length_tup (n := n) e8
    have l9 := length_tup (n := n) e9
    have l10 := length_tup (n := n) e10
    refine ⟨_, l7, _, l8, _, l9, _, l10, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hE]; names_simp; exact tval_tup e7
    · rw [hA1]; names_simp; rw [tval_tup e7, tval_tup e8]; omega
    · rw [hA2]; names_simp; rw [tval_tup e7, tval_tup e8, tval_tup e9]; omega
    · rw [hA3]; names_simp; rw [tval_tup e9, tval_tup e10]
    · rw [hC]; names_simp; rw [tval_tup e10]; omega

variable (D S) in
-- The non-input stacks of row `v` are empty.
def OthSem (v : List (Fin n)) : Prop :=
  ∀ w : List (Fin n), w.length = D.k2 → ∀ s < D.KK, s ≠ D.sIn → S (D.cellS s 0) (v ++ w)

variable (D S) in
-- The bits of `aL + 1` up to `aT` on the input stack of row `v`.
def NatSem (v : List (Fin n)) (aL aT : Fin n) : Prop :=
  ∀ i : Fin n, i ≤ aT → ∀ w : List (Fin n), w.length = D.k2 →
    (tval n w = 2 * i.val → S (D.cellS D.sIn (D.cBit true)) (v ++ w)) ∧
    (tval n w = 2 * i.val + 1 →
      ((aL.val + 1).testBit i.val → S (D.cellS D.sIn (D.cBit true)) (v ++ w)) ∧
      (¬ (aL.val + 1).testBit i.val → S (D.cellS D.sIn (D.cBit false)) (v ++ w)))

variable (D S) in
-- The end marker of the number part at depth `B - 1`.
def BaseSem (v : List (Fin n)) (B : ℕ) : Prop :=
  ∀ w : List (Fin n), w.length = D.k2 → B = tval n w + 1 →
    S (D.cellS D.sIn (D.cBit false)) (v ++ w)

variable (D S) in
-- The edge table from depth `B` on.
def TabSem (v : List (Fin n)) (B : ℕ) : Prop :=
  ∀ a b : Fin n, ∀ w : List (Fin n), w.length = D.k2 →
    (tval n w = B + 3 * (a.val * n + b.val) + 0 → S (D.cellS D.sIn (D.cBit true)) (v ++ w)) ∧
    (tval n w = B + 3 * (a.val * n + b.val) + 1 →
      (S 0 [a, b] → S (D.cellS D.sIn (D.cBit true)) (v ++ w)) ∧
      (¬ S 0 [a, b] → S (D.cellS D.sIn (D.cBit false)) (v ++ w))) ∧
    (tval n w = B + 3 * (a.val * n + b.val) + 2 → S (D.cellS D.sIn (D.cBit false)) (v ++ w))

variable (D S) in
-- The separator at depth `X`.
def SepSem (v : List (Fin n)) (X : ℕ) : Prop :=
  ∀ w : List (Fin n), w.length = D.k2 → tval n w = X → S (D.cellS D.sIn D.cSep) (v ++ w)

variable (D S) in
-- Certificate codes past depth `X`.
def CertSem (v : List (Fin n)) (X : ℕ) : Prop :=
  ∀ w : List (Fin n), w.length = D.k2 → X < tval n w →
    S (D.cellS D.sIn 0) (v ++ w) ∨ S (D.cellS D.sIn (D.cY false)) (v ++ w) ∨
      S (D.cellS D.sIn (D.cY true)) (v ++ w)

variable (D S) in
-- No gaps in the certificate.
def GapSem (v : List (Fin n)) (X : ℕ) : Prop :=
  ∀ w : List (Fin n), w.length = D.k2 → ∀ w' : List (Fin n), w'.length = D.k2 →
    tval n w' = tval n w + 1 → X < tval n w → S (D.cellS D.sIn 0) (v ++ w) →
      S (D.cellS D.sIn 0) (v ++ w')

variable (D S) in
-- Empty cells past depth `Q`.
def EndSem (v : List (Fin n)) (Q : ℕ) : Prop :=
  ∀ w : List (Fin n), w.length = D.k2 → Q < tval n w → S (D.cellS D.sIn 0) (v ++ w)

variable (D S) in
-- What the first-row constraint says, for the constants `last`, `top`, `Base`, `X`, `Q`.
def InitSem (aL aT : Fin n) (B X Q : ℕ) : Prop :=
  ∀ v : List (Fin n), v.length = D.k1 → tval n v = 0 →
    S (labS D.uInit) v ∧ OthSem D S v ∧ NatSem D S v aL aT ∧ BaseSem D S v B ∧ TabSem D S v B ∧
      SepSem D S v X ∧ CertSem D S v X ∧ GapSem D S v X ∧ EndSem D S v Q

theorem eval_others (ρ : ℕ → Fin n) :
    Eval S (alls (D.nb 0) (conj (((List.range D.KK).filter (· ≠ D.sIn)).map fun s =>
      D.cellAt s 0 D.τ (D.nb 0)))) ρ ↔ OthSem D S (D.τ.map ρ) := by
  rw [eval_alls_nb]
  unfold OthSem
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  rw [eval_conj]
  constructor
  · intro h s hs hne
    have := h _ (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨List.mem_range.2 hs, by simpa using hne⟩,
      rfl⟩)
    rw [eval_cellAt] at this; names_simp at this; exact this
  · intro h φ hφ
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hφ
    obtain ⟨hs1, hs2⟩ := List.mem_filter.1 hs
    rw [eval_cellAt]; names_simp; exact h s (List.mem_range.1 hs1) (by simpa using hs2)

theorem eval_natPart (hS : Std D S) (hL : Large D (n := n)) (ρ : ℕ → Fin n) :
    Eval S D.natPart ρ ↔ NatSem D S (D.τ.map ρ) (ρ (D.vv 1)) (ρ (D.vv 0)) := by
  simp only [Data.natPart, Data.vi, Data.vtop, Data.vlast, Data.ι, eval_all, NatSem]
  refine forall_congr' fun a => ?_
  rw [eval_imp, eval_leV hS]
  refine imp_congr (by names_simp) ?_
  rw [eval_alls_nb]
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  rw [eval_conj_cons, eval_conj_cons, eval_conj_nil, and_true, eval_imp, eval_imp]
  refine and_congr (imp_congr ?_ ?_) (imp_congr ?_ ?_)
  · rw [eval_g1 hS hL]; names_simp
  · rw [eval_inCell]; names_simp
  · rw [eval_g2 hS hL]; names_simp
  · simp only [Eval, eval_imp, eval_inCell, List.map_cons, List.map_nil, hS.cnt]; names_simp

theorem eval_baseCell (hS : Std D S) (ρ : ℕ → Fin n) :
    Eval S (alls (D.nb 0) (imp (tAddConst ltS 1 (D.nb 0) (D.nb 6) D.fr) (D.inCell (D.cBit false))))
      ρ ↔ BaseSem D S (D.τ.map ρ) (tval n ((D.nb 6).map ρ)) := by
  rw [eval_alls_nb]
  unfold BaseSem
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  rw [eval_imp, eval_tAddConst hS.lt 1 (names_nb2 D (i := 0) (j := 6) (by norm_num) (by norm_num)
    (by norm_num)) (by rw [length_nb, length_nb]), eval_inCell]
  names_simp

theorem eval_tablePart (hS : Std D S) (hL : Large D (n := n)) (ρ : ℕ → Fin n) :
    Eval S D.tablePart ρ ↔ TabSem D S (D.τ.map ρ) (tval n ((D.nb 6).map ρ)) := by
  simp only [Data.tablePart, Data.va, Data.vbb, Data.ι, eval_all, TabSem]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [eval_alls_nb]
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  rw [eval_conj_cons, eval_conj_cons, eval_conj_cons, eval_conj_nil, and_true, eval_imp, eval_imp,
    eval_imp]
  refine and_congr (imp_congr ?_ ?_) (and_congr (imp_congr ?_ ?_) (imp_congr ?_ ?_))
  · rw [eval_blockPos hS hL]; names_simp
  · rw [eval_inCell]; names_simp
  · rw [eval_blockPos hS hL]; names_simp
  · simp only [Eval, eval_imp, eval_inCell, List.map_cons, List.map_nil]; names_simp
  · rw [eval_blockPos hS hL]; names_simp
  · rw [eval_inCell]; names_simp

theorem eval_sepCell (ρ : ℕ → Fin n) :
    Eval S (alls (D.nb 0) (imp (tEqL (D.nb 0) (D.nb 4)) (D.inCell D.cSep))) ρ ↔
      SepSem D S (D.τ.map ρ) (tval n ((D.nb 4).map ρ)) := by
  rw [eval_alls_nb]
  unfold SepSem
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  rw [eval_imp, eval_tEqL (by rw [length_nb, length_nb]), eval_inCell]
  names_simp
  exact imp_congr ⟨fun h => by rw [h], fun h => tval_inj hw (by rw [List.length_map, length_nb]) h⟩
    Iff.rfl

theorem eval_certCell (hS : Std D S) (ρ : ℕ → Fin n) :
    Eval S (alls (D.nb 0) (imp (tLt ltS (D.nb 4) (D.nb 0) D.fr)
      (disj [D.inCell 0, D.inCell (D.cY false), D.inCell (D.cY true)]))) ρ ↔
      CertSem D S (D.τ.map ρ) (tval n ((D.nb 4).map ρ)) := by
  rw [eval_alls_nb]
  unfold CertSem
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  rw [eval_imp, eval_tLt hS.lt (names_nb2 D (i := 4) (j := 0) (by norm_num) (by norm_num)
    (by norm_num)) (by rw [length_nb, length_nb])]
  simp only [disj, Eval, eval_ff, or_false, eval_inCell]
  names_simp

theorem eval_gapCell (hS : Std D S) (ρ : ℕ → Fin n) :
    Eval S (alls (D.nb 0) (alls (D.nb 1) (imp (.and (tSucc ltS (D.nb 0) (D.nb 1) D.fr)
      (tLt ltS (D.nb 4) (D.nb 0) D.fr)) (imp (D.inCell 0) (D.cellAt D.sIn 0 D.τ (D.nb 1)))))) ρ ↔
      GapSem D S (D.τ.map ρ) (tval n ((D.nb 4).map ρ)) := by
  rw [eval_alls_nb]
  unfold GapSem
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  rw [eval_alls_nb]
  refine forall_congr' fun w' => forall_congr' fun hw' => ?_
  simp only [Eval, eval_imp, eval_inCell, eval_cellAt, and_imp,
    eval_tSucc hS.lt (names_nb2 D (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num))
      (by rw [length_nb, length_nb]),
    eval_tLt hS.lt (names_nb2 D (i := 4) (j := 0) (by norm_num) (by norm_num) (by norm_num))
      (by rw [length_nb, length_nb])]
  names_simp

theorem eval_endCell (hS : Std D S) (ρ : ℕ → Fin n) :
    Eval S (alls (D.nb 0) (imp (tLt ltS (D.nb 5) (D.nb 0) D.fr) (D.inCell 0))) ρ ↔
      EndSem D S (D.τ.map ρ) (tval n ((D.nb 5).map ρ)) := by
  rw [eval_alls_nb]
  unfold EndSem
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  rw [eval_imp, eval_tLt hS.lt (names_nb2 D (i := 5) (j := 0) (by norm_num) (by norm_num)
    (by norm_num)) (by rw [length_nb, length_nb]), eval_inCell]
  names_simp

theorem eval_initRow (hS : Std D S) (hL : Large D (n := n)) (ρ : ℕ → Fin n) :
    Eval S D.initRow ρ ↔ InitSem D S (ρ (D.vv 1)) (ρ (D.vv 0)) (tval n ((D.nb 6).map ρ))
      (tval n ((D.nb 4).map ρ)) (tval n ((D.nb 5).map ρ)) := by
  rw [Data.initRow, eval_alls_τ]
  unfold InitSem
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  rw [eval_imp, eval_tZero hS.lt (names_τ D)]
  names_simp
  refine imp_congr_right fun _ => ?_
  simp only [Data.ι, Data.ι', Data.X, Data.Q, Data.Bs, eval_conj_cons, eval_conj_nil, and_true,
    Eval, eval_others, eval_natPart hS hL, eval_baseCell hS, eval_tablePart hS hL, eval_sepCell,
    eval_certCell hS, eval_gapCell hS, eval_endCell hS]
  names_simp

theorem eval_constPart (hS : Std D S) (hL : Large D (n := n)) (hco : ∀ c ∈ D.coeffs, c < n)
    (ρ : ℕ → Fin n) :
    Eval S D.constPart ρ ↔ ∃ aL aT : Fin n, ∃ vB : List (Fin n), vB.length = D.k2 ∧
      ∃ vX : List (Fin n), vX.length = D.k2 ∧ ∃ vQ : List (Fin n), vQ.length = D.k2 ∧
      aL.val + 1 = n ∧ ((aL.val + 1).testBit aT.val ∧
        ∀ a : Fin n, aT < a → ¬ (aL.val + 1).testBit a.val) ∧
      tval n vB = 2 * aT.val + 3 ∧ tval n vX = tval n vB + 3 * (n * n) ∧
      tval n vQ = tval n vX + hornerVal D.coeffs (tval n vX) ∧
      InitSem D S aL aT (tval n vB) (tval n vX) (tval n vQ) := by
  simp only [Data.constPart, Data.vlast, Data.vtop, Data.Bs, Data.X, Data.Q, exs, Eval,
    eval_exs_nb, eval_conj_cons, eval_conj_nil, and_true]
  refine exists_congr fun aL => exists_congr fun aT => ?_
  refine exists_congr fun vB => and_congr_right fun hB => ?_
  refine exists_congr fun vX => and_congr_right fun hX => ?_
  refine exists_congr fun vQ => and_congr_right fun hQ => ?_
  rw [eval_isLast hS.lt (vv_lt_fr D (i := 1) (by norm_num)), eval_topBit hS, eval_baseDef hS hL,
    eval_xDef hS hL, eval_initRow hS hL]
  names_simp
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have e := (eval_qDef hS hL hco _).1 h5
    names_simp at e
    exact ⟨h1, h2, h3, h4, e, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4,
      (eval_qDef hS hL hco _).2 (by names_simp; omega) (by names_simp; exact h5), h6⟩

/-- Bit `size n - 1` of a positive `n` is set. -/
private theorem testBit_size_sub_one {n : ℕ} (hn : 1 ≤ n) : n.testBit (n.size - 1) = true := by
  have hp := Nat.size_pos.2 hn
  have e1 : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.1 (by omega)
  have e2 : n < 2 ^ n.size := Nat.lt_size_self n
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have : n / 2 ^ (n.size - 1) = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using e1
    · have : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  simp [this]

/-- The top bit: a bit of `n` with no set bit above it below `n` is bit `size n - 1`. -/
private theorem top_eq {n T : ℕ} (hn : 1 ≤ n) (hT : n.testBit T = true)
    (h : ∀ a < n, T < a → n.testBit a = false) : T + 1 = n.size := by
  have h1 : T < n.size := Nat.lt_size.2 (Nat.ge_two_pow_of_testBit hT)
  have hs : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  have hp := Nat.size_pos.2 hn
  by_contra hne
  have h2 := h (n.size - 1) (by omega) (by omega)
  have h3 := testBit_size_sub_one hn
  rw [h2] at h3
  exact Bool.false_ne_true h3

/-! ### The input-stack codes of the first row -/

section InRow

variable (D : Data) {n : ℕ} {t : List Bool} (y : List Bool)

theorem inRow_bit0 {i : ℕ} (hi : i < n.size) : D.inRow n t y (2 * i) = D.cBit true := by
  rw [Data.inRow,
    ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 * i < 2 * n.size + 1 + 3 * t.length)),
    Tableau.xLayout, ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 * i < 2 * n.size)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 * i % 2 = 0)), Option.getD_some]

theorem inRow_bit1 {i : ℕ} (hi : i < n.size) :
    D.inRow n t y (2 * i + 1) = D.cBit (n.testBit i) := by
  rw [Data.inRow,
    ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 * i + 1 < 2 * n.size + 1 + 3 * t.length)),
    Tableau.xLayout, ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 * i + 1 < 2 * n.size)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (2 * i + 1) % 2 = 0)),
    show (2 * i + 1) / 2 = i by omega, Option.getD_some]

theorem inRow_base : D.inRow n t y (2 * n.size) = D.cBit false := by
  rw [Data.inRow,
    ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 * n.size < 2 * n.size + 1 + 3 * t.length)),
    Tableau.xLayout, ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 2 * n.size < 2 * n.size)),
    ite_eq_left_of_eq_true _ _ (eq_true (rfl : 2 * n.size = 2 * n.size)), Option.getD_some]

theorem inRow_tab {m : ℕ} (hm : m < t.length) (r : ℕ) (hr : r < 3) :
    D.inRow n t y (2 * n.size + 1 + 3 * m + r) =
      D.cBit (if r = 0 then true else if r = 1 then t.getD m false else false) := by
  rw [Data.inRow,
    ite_eq_left_of_eq_true _ _ (eq_true (by omega :
      2 * n.size + 1 + 3 * m + r < 2 * n.size + 1 + 3 * t.length)),
    Tableau.xLayout,
    ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 2 * n.size + 1 + 3 * m + r < 2 * n.size)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 2 * n.size + 1 + 3 * m + r = 2 * n.size)),
    show 2 * n.size + 1 + 3 * m + r - 2 * n.size - 1 = 3 * m + r by omega,
    show (3 * m + r) / 3 = m by omega, show (3 * m + r) % 3 = r by omega,
    ite_eq_left_of_eq_true _ _ (eq_true hm), Option.getD_some]

theorem inRow_tab0 {m : ℕ} (hm : m < t.length) :
    D.inRow n t y (2 * n.size + 1 + 3 * m + 0) = D.cBit true :=
  inRow_tab D y hm 0 (by norm_num)

theorem inRow_tab1 {m : ℕ} (hm : m < t.length) :
    D.inRow n t y (2 * n.size + 1 + 3 * m + 1) = D.cBit (t.getD m false) :=
  inRow_tab D y hm 1 (by norm_num)

theorem inRow_tab2 {m : ℕ} (hm : m < t.length) :
    D.inRow n t y (2 * n.size + 1 + 3 * m + 2) = D.cBit false :=
  inRow_tab D y hm 2 (by norm_num)

theorem inRow_sep : D.inRow n t y (2 * n.size + 1 + 3 * t.length) = D.cSep := by
  rw [Data.inRow, ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl _)),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]

theorem inRow_cert {j : ℕ} (hj : 2 * n.size + 1 + 3 * t.length < j) :
    D.inRow n t y j = (y[j - (2 * n.size + 1 + 3 * t.length) - 1]?).elim 0 D.cY := by
  rw [Data.inRow, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

end InRow

theorem mul_add_lt_sq {n : ℕ} (a b : Fin n) : a.val * n + b.val < n * n := by
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt a.isLt)
  rw [Nat.succ_mul] at this
  have := b.isLt
  omega

/-- **The first row, read off the relations.** Under the standard interpretation, the size
assumptions and well-formed data, let $(n, t)$ be a graph with $|t| = n^2$ whose edges are given by
relation symbol $0$, let every coefficient of the certificate bound be below $n$, and let
$X + p(X) + 2 \le n^{k_2}$ for $X = 2b + 1 + 3n^2$, where $b$ is the number of binary digits of $n$.
If the tableau relations are functional and the first row with its constants holds, then there is a
certificate $y$ with $|y| \le p(X)$ such that the label/state code read off the relations at time
$0$ is the initial one and the cell code at time $0$, stack $s$ and depth $j < n^{k_2}$ is the
input-stack code of the first row for $(n, t)$ and $y$ on the input stack and $0$ on every other
stack. -/
theorem constPart_sound (hS : Std D S) (hL : Large D (n := n)) (hW : WF D) {t : List Bool}
    (ht : t.length = n * n)
    (hedge : ∀ a b : Fin n, S 0 [a, b] ↔ t.getD (a.val * n + b.val) false = true)
    (hco : ∀ c ∈ D.coeffs, c < n)
    (hcap : 2 * n.size + 1 + 3 * (n * n) + hornerVal D.coeffs (2 * n.size + 1 + 3 * (n * n)) + 2 ≤
      n ^ D.k2)
    (hF : FunOK D S) (ρ : ℕ → Fin n) (h : Eval S D.constPart ρ) :
    ∃ y : List Bool, y.length ≤ hornerVal D.coeffs (2 * n.size + 1 + 3 * (n * n)) ∧
      labF D S 0 = D.uInit ∧
      ∀ s < D.KK, ∀ j < n ^ D.k2, cellF D S 0 s j = if s = D.sIn then D.inRow n t y j else 0 := by
  have hn := hL.two_le
  have hk2 := hL.k2_ge
  rw [eval_constPart hS hL hco] at h
  obtain ⟨aL, aT, vB, hvB, vX, hvX, vQ, hvQ, hlast, htop, hB, hX, hQ, hI⟩ := h
  rw [hlast] at htop
  have hsz : aT.val + 1 = n.size := top_eq (by omega) htop.1 fun a ha hTa => by
    simpa using htop.2 ⟨a, ha⟩ (Fin.lt_def.2 hTa)
  have hsn : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  have hB' : tval n vB = 2 * n.size + 1 := by omega
  have hX' : tval n vX = 2 * n.size + 1 + 3 * (n * n) := by omega
  rw [hX'] at hQ
  rw [hB', hX', hQ] at hI
  have hp1 : 0 < n ^ D.k1 := pow_pos (by omega) _
  obtain ⟨hlab, hoth, hnat, hbase, htab, hsep, hcert, hgap, hend⟩ :=
    hI _ (length_tup hp1) (tval_tup hp1)
  have hT : ∀ j < n ^ D.k2, (tup n D.k2 j).length = D.k2 ∧ tval n (tup n D.k2 j) = j :=
    fun j hj => ⟨length_tup hj, tval_tup hj⟩
  have hC : ∀ j < n ^ D.k2, ∀ c < D.g,
      S (D.cellS D.sIn c) (tup n D.k1 0 ++ tup n D.k2 j) → cellF D S 0 D.sIn j = c :=
    fun j hj c hc h => cellF_eq hF hp1 hW.sIn_lt hj hc h
  -- the certificate positions
  have F7 : ∀ j, 2 * n.size + 1 + 3 * (n * n) +
      hornerVal D.coeffs (2 * n.size + 1 + 3 * (n * n)) < j → j < n ^ D.k2 →
      cellF D S 0 D.sIn j = 0 := fun j hj1 hj2 =>
    hC _ hj2 _ hW.g_pos (hend _ (hT j hj2).1 (by rw [(hT j hj2).2]; exact hj1))
  have hP0 : cellF D S 0 D.sIn (2 * n.size + 1 + 3 * (n * n) + 1 +
      hornerVal D.coeffs (2 * n.size + 1 + 3 * (n * n))) = 0 := F7 _ (by omega) (by omega)
  have hex : ∃ k, cellF D S 0 D.sIn (2 * n.size + 1 + 3 * (n * n) + 1 + k) = 0 := ⟨_, hP0⟩
  have hLP : Nat.find hex ≤ hornerVal D.coeffs (2 * n.size + 1 + 3 * (n * n)) :=
    Nat.find_min' hex hP0
  have hzero : ∀ k, Nat.find hex ≤ k → 2 * n.size + 1 + 3 * (n * n) + 1 + k < n ^ D.k2 →
      cellF D S 0 D.sIn (2 * n.size + 1 + 3 * (n * n) + 1 + k) = 0 := by
    intro k hk hk2
    induction k, hk using Nat.le_induction with
    | base => exact Nat.find_spec hex
    | succ k hk ih =>
      have h0 := ih (by omega)
      obtain ⟨hl, hv⟩ := hT _ (by omega : 2 * n.size + 1 + 3 * (n * n) + 1 + k < n ^ D.k2)
      obtain ⟨hl', hv'⟩ := hT _ hk2
      have hs := (cellF_spec hF hp1 hW.sIn_lt
        (by omega : 2 * n.size + 1 + 3 * (n * n) + 1 + k < n ^ D.k2)).2
      rw [h0] at hs
      exact hC _ hk2 _ hW.g_pos (hgap _ hl _ hl' (by rw [hv, hv']; omega) (by rw [hv]; omega) hs)
  refine ⟨(List.range (Nat.find hex)).map fun k =>
      decide (cellF D S 0 D.sIn (2 * n.size + 1 + 3 * (n * n) + 1 + k) = D.cY true),
    by rw [List.length_map, List.length_range]; exact hLP,
    labF_eq hF hp1 hW.uInit_lt hlab, ?_⟩
  intro s hs j hj
  obtain ⟨hl, hv⟩ := hT j hj
  split_ifs with hsi
  swap
  · exact cellF_eq hF hp1 hs hj hW.g_pos (hoth _ hl s hs hsi)
  subst hsi
  rcases Nat.lt_or_ge j (2 * n.size) with h1 | h1
  · -- the bits of `n`
    have hi : j / 2 < n.size := by omega
    have hN := hnat ⟨j / 2, by omega⟩ (Fin.le_def.2 (by change j / 2 ≤ aT.val; omega)) _ hl
    rw [hlast] at hN
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [inRow_bit0 D _ (by omega)]
      exact hC _ hj _ (hW.cBit_lt _) (hN.1 (by rw [hv]; change 2 * i = 2 * (2 * i / 2); omega))
    · rw [inRow_bit1 D _ (by omega)]
      have h2 := hN.2 (by rw [hv]; change 2 * i + 1 = 2 * ((2 * i + 1) / 2) + 1; omega)
      have e : (2 * i + 1) / 2 = i := by omega
      simp only [e] at h2
      cases hb : n.testBit i
      · exact hC _ hj _ (hW.cBit_lt _) (h2.2 (by simp [hb]))
      · exact hC _ hj _ (hW.cBit_lt _) (h2.1 hb)
  rcases Nat.lt_or_ge j (2 * n.size + 1) with h2 | h2
  · -- the end marker of the number
    obtain rfl : j = 2 * n.size := by omega
    rw [inRow_base]
    exact hC _ hj _ (hW.cBit_lt _) (hbase _ hl (by rw [hv]))
  rcases Nat.lt_or_ge j (2 * n.size + 1 + 3 * (n * n)) with h3 | h3
  · -- the edge table
    have hm : (j - (2 * n.size + 1)) / 3 < n * n := by omega
    have hjr : j = 2 * n.size + 1 + 3 * ((j - (2 * n.size + 1)) / 3) +
        (j - (2 * n.size + 1)) % 3 := by omega
    have hmt : (j - (2 * n.size + 1)) / 3 < t.length := by rw [ht]; exact hm
    obtain ⟨m, hm'⟩ : ∃ m, m = (j - (2 * n.size + 1)) / 3 := ⟨_, rfl⟩
    rw [← hm'] at hm hjr hmt
    have hmn : m / n < n := Nat.div_lt_of_lt_mul hm
    have hmod : m % n < n := Nat.mod_lt _ (by omega)
    have hab : (⟨m / n, hmn⟩ : Fin n).val * n + (⟨m % n, hmod⟩ : Fin n).val = m :=
      Nat.div_add_mod' m n
    have hE := htab ⟨m / n, hmn⟩ ⟨m % n, hmod⟩ _ hl
    have hed := hedge ⟨m / n, hmn⟩ ⟨m % n, hmod⟩
    rw [hab] at hE hed
    rcases (by omega : (j - (2 * n.size + 1)) % 3 = 0 ∨ (j - (2 * n.size + 1)) % 3 = 1 ∨
      (j - (2 * n.size + 1)) % 3 = 2) with hr | hr | hr <;> rw [hr] at hjr <;>
      conv_rhs => rw [hjr]
    · rw [inRow_tab0 D _ hmt]
      exact hC _ hj _ (hW.cBit_lt _) (hE.1 (by rw [hv]; omega))
    · rw [inRow_tab1 D _ hmt]
      have hv1 : tval n (tup n D.k2 j) = 2 * n.size + 1 + 3 * m + 1 := by rw [hv]; omega
      cases hb : t.getD m false
      · exact hC _ hj _ (hW.cBit_lt _) (hE.2.1 hv1 |>.2 fun h0 => by
          have := hed.1 h0; rw [hb] at this; exact Bool.false_ne_true this)
      · exact hC _ hj _ (hW.cBit_lt _) ((hE.2.1 hv1).1 (hed.2 hb))
    · rw [inRow_tab2 D _ hmt]
      exact hC _ hj _ (hW.cBit_lt _) (hE.2.2 (by rw [hv]; omega))
  rcases Nat.lt_or_ge j (2 * n.size + 1 + 3 * (n * n) + 1) with h4 | h4
  · -- the separator
    obtain rfl : j = 2 * n.size + 1 + 3 * (n * n) := by omega
    have hs' : ∀ y' : List Bool, D.inRow n t y' (2 * n.size + 1 + 3 * (n * n)) = D.cSep :=
      fun y' => by rw [← ht]; exact inRow_sep D y'
    rw [hs']
    exact hC _ hj _ hW.cSep_lt (hsep _ hl (by rw [hv]))
  · -- the certificate
    have hc' : 2 * n.size + 1 + 3 * t.length < j := by rw [ht]; omega
    rw [inRow_cert D _ hc', ht]
    obtain ⟨k, rfl⟩ : ∃ k, j = 2 * n.size + 1 + 3 * (n * n) + 1 + k :=
      ⟨j - (2 * n.size + 1 + 3 * (n * n)) - 1, by omega⟩
    rw [show 2 * n.size + 1 + 3 * (n * n) + 1 + k - (2 * n.size + 1 + 3 * (n * n)) - 1 = k by
      omega]
    by_cases hk : k < Nat.find hex
    · have hne : cellF D S 0 D.sIn (2 * n.size + 1 + 3 * (n * n) + 1 + k) ≠ 0 :=
        Nat.find_min hex hk
      rcases hcert _ hl (by rw [hv]; omega) with h | h | h
      · exact absurd (hC _ hj _ hW.g_pos h) hne
      · have hc := hC _ hj _ (hW.cY_lt _) h
        simp [List.getElem?_range hk, hc, hW.cY_ne]
      · have hc := hC _ hj _ (hW.cY_lt _) h
        simp [List.getElem?_range hk, hc]
    · rw [List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega),
        Option.elim_none]
      exact hzero k (by omega) hj


/-- **Relations describing the first row satisfy its constraints.** Under the standard
interpretation, the size assumptions and well-formed data, let $(n, t)$ be a graph with $|t| = n^2$
whose edges are given by relation symbol $0$, let every coefficient of the certificate bound be
below $n$, let $X + p(X) + 2 \le n^{k_2}$ for $X = 2b + 1 + 3n^2$, where $b$ is the number of binary
digits of $n$, and let $y$ be a certificate with $|y| \le p(X)$. If at the time step of value $0$
the label/state relations hold exactly for the initial code and the cell relations exactly for the
input-stack codes of the first row for $(n, t)$ and $y$ on the input stack and the empty code on the
other stacks, then the first row with its constants holds, for every assignment. -/
theorem constPart_complete (hS : Std D S) (hL : Large D (n := n)) (hW : WF D) {t : List Bool}
    (ht : t.length = n * n)
    (hedge : ∀ a b : Fin n, S 0 [a, b] ↔ t.getD (a.val * n + b.val) false = true)
    (hco : ∀ c ∈ D.coeffs, c < n)
    (hcap : 2 * n.size + 1 + 3 * (n * n) + hornerVal D.coeffs (2 * n.size + 1 + 3 * (n * n)) + 2 ≤
      n ^ D.k2)
    {y : List Bool} (hy : y.length ≤ hornerVal D.coeffs (2 * n.size + 1 + 3 * (n * n)))
    (hlab : ∀ u < D.A0, ∀ v : List (Fin n), v.length = D.k1 → tval n v = 0 →
      (S (labS u) v ↔ u = D.uInit))
    (hcell : ∀ s < D.KK, ∀ c < D.g, ∀ v w : List (Fin n), v.length = D.k1 → w.length = D.k2 →
      tval n v = 0 → (S (D.cellS s c) (v ++ w) ↔
        c = if s = D.sIn then D.inRow n t y (tval n w) else 0))
    (ρ : ℕ → Fin n) : Eval S D.constPart ρ := by
  have hn := hL.two_le
  have hk2 := hL.k2_ge
  rw [eval_constPart hS hL hco]
  have hsn : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  have hsp : 0 < n.size := Nat.size_pos.2 (by omega)
  have eB : 2 * n.size + 1 < n ^ D.k2 := by omega
  have eX : 2 * n.size + 1 + 3 * (n * n) < n ^ D.k2 := by omega
  have eQ : 2 * n.size + 1 + 3 * (n * n) + hornerVal D.coeffs (2 * n.size + 1 + 3 * (n * n)) <
    n ^ D.k2 := by omega
  obtain ⟨aL, haL⟩ : ∃ a : Fin n, a.val + 1 = n := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
  obtain ⟨aT, haT⟩ : ∃ a : Fin n, a.val + 1 = n.size := ⟨⟨n.size - 1, by omega⟩, by simp; omega⟩
  refine ⟨aL, aT, _, length_tup eB, _, length_tup eX, _, length_tup eQ, haL, ⟨?_, ?_⟩, ?_, ?_, ?_,
    ?_⟩
  · rw [haL, show aT.val = n.size - 1 by omega]; exact testBit_size_sub_one (by omega)
  · intro a ha
    rw [haL, Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.lt_size_self n)
      (Nat.pow_le_pow_right (by norm_num) (by have := Fin.lt_def.1 ha; omega)))]
    simp
  · rw [tval_tup eB]; omega
  · rw [tval_tup eX, tval_tup eB]
  · rw [tval_tup eQ, tval_tup eX]
  rw [tval_tup eB, tval_tup eX, tval_tup eQ]
  intro v hv hv0
  have hcin : ∀ c < D.g, ∀ w : List (Fin n), w.length = D.k2 →
      (S (D.cellS D.sIn c) (v ++ w) ↔ c = D.inRow n t y (tval n w)) := fun c hc w hw => by
    simpa using hcell _ hW.sIn_lt c hc v w hv hw hv0
  have hin : ∀ c < D.g, ∀ w : List (Fin n), w.length = D.k2 →
      c = D.inRow n t y (tval n w) → S (D.cellS D.sIn c) (v ++ w) :=
    fun c hc w hw h => (hcin c hc w hw).2 h
  have hX : 2 * n.size + 1 + 3 * (n * n) = 2 * n.size + 1 + 3 * t.length := by rw [ht]
  refine ⟨(hlab _ hW.uInit_lt v hv hv0).2 rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw s hs hne
    exact (hcell s hs 0 hW.g_pos v w hv hw hv0).2 (by simp [hne])
  · intro i hi w hw
    have hi' : i.val < n.size := by have := Fin.le_def.1 hi; omega
    rw [haL]
    refine ⟨fun h => hin _ (hW.cBit_lt _) w hw (by rw [h, inRow_bit0 D y hi']),
      fun h => ⟨fun hb => hin _ (hW.cBit_lt _) w hw (by rw [h, inRow_bit1 D y hi', hb]),
        fun hb => hin _ (hW.cBit_lt _) w hw ?_⟩⟩
    rw [h, inRow_bit1 D y hi', Bool.eq_false_iff.2 hb]
  · intro w hw h
    exact hin _ (hW.cBit_lt _) w hw (by rw [show tval n w = 2 * n.size by omega, inRow_base])
  · intro a b w hw
    have hm : a.val * n + b.val < t.length := by rw [ht]; exact mul_add_lt_sq a b
    refine ⟨fun h => hin _ (hW.cBit_lt _) w hw (by rw [h, inRow_tab0 D y hm]),
      fun h => ⟨fun he => hin _ (hW.cBit_lt _) w hw
          (by rw [h, inRow_tab1 D y hm, (hedge a b).1 he]),
        fun he => hin _ (hW.cBit_lt _) w hw ?_⟩,
      fun h => hin _ (hW.cBit_lt _) w hw (by rw [h, inRow_tab2 D y hm])⟩
    rw [h, inRow_tab1 D y hm, Bool.eq_false_iff.2 fun h' => he ((hedge a b).2 h')]
  · intro w hw h
    exact hin _ hW.cSep_lt w hw (by rw [h, hX, inRow_sep])
  · intro w hw h
    rw [hX] at h
    rcases hyk : y[tval n w - (2 * n.size + 1 + 3 * t.length) - 1]? with _ | b
    · exact Or.inl (hin _ hW.g_pos w hw (by rw [inRow_cert D y h, hyk, Option.elim_none]))
    · cases b
      · exact Or.inr (Or.inl (hin _ (hW.cY_lt _) w hw
          (by rw [inRow_cert D y h, hyk, Option.elim_some])))
      · exact Or.inr (Or.inr (hin _ (hW.cY_lt _) w hw
          (by rw [inRow_cert D y h, hyk, Option.elim_some])))
  · intro w hw w' hw' hsucc hlt h0
    rw [hX] at hlt
    have e0 := (hcin 0 hW.g_pos w hw).1 h0
    rw [inRow_cert D y hlt] at e0
    have hnone : y[tval n w - (2 * n.size + 1 + 3 * t.length) - 1]? = none := by
      rcases hyk : y[tval n w - (2 * n.size + 1 + 3 * t.length) - 1]? with _ | b
      · rfl
      · rw [hyk, Option.elim_some] at e0
        exact absurd e0.symm (Nat.pos_iff_ne_zero.1 (hW.cY_pos b))
    have hlen := List.getElem?_eq_none_iff.1 hnone
    refine hin _ hW.g_pos w' hw' ?_
    rw [inRow_cert D y (by omega), List.getElem?_eq_none (by omega), Option.elim_none]
  · intro w hw h
    refine hin _ hW.g_pos w hw ?_
    rw [inRow_cert D y (by omega), List.getElem?_eq_none (by omega), Option.elim_none]


end Sentence

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
