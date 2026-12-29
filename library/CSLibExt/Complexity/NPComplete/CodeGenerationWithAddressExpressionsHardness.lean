/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.List.OfFn

/-!
# Hardness of code generation with address expressions

This module proves a polynomial-time many-one reduction from 3SAT to CODE GENERATION WITH
ADDRESS EXPRESSIONS.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions

open BitstringEncoding ComplexityTheory
open Cslib.Complexity

private abbrev Bits := List Bool
private abbrev Literals := ℕ → ℕ → Option Bool

private inductive Expr
  | label (j : ℕ)
  | offset (j k : ℕ)
  | constant (k : ℕ)

private def Expr.encode : Expr → ℕ × ℕ × ℕ
  | .label j => (0, j, 0)
  | .offset j k => (1, j, k)
  | .constant k => (3, 0, k)

private def Expr.eval (f : ℕ → ℕ) : Expr → ℕ
  | .label j => f j
  | .offset j k => f j + k
  | .constant k => k

private structure Grid where
  vars : ℕ
  clauses : ℕ

namespace Grid

variable (G : Grid)

private def cells := G.vars + G.clauses
private def slots := G.vars + 2
private def slack := G.cells * (G.vars + 1)
private def guard := G.slack + 1
private def width := G.guard + G.slots
private def span := G.width + (G.vars + 1)
private def index (c t : ℕ) := t + c * G.width
private def floor (c : ℕ) := c * G.span
private def first (c : ℕ) := G.floor c + G.guard + 1
private def start (c : ℕ) := G.index c G.guard
private def marker (c : ℕ) := G.start c + 1
private def size := G.start G.cells
private def bound := G.floor G.cells + G.guard

private theorem guard_pos : 0 < G.guard := Nat.succ_pos _

private theorem guard_lt_width : G.guard < G.width := by simp [width, slots]

private theorem index_next (c : ℕ) : G.index c G.width = G.index (c + 1) 0 := by
  simp [index, Nat.add_mul, Nat.add_comm]

private theorem idx_mod {c t : ℕ} (h : t < G.width) : G.index c t % G.width = t := by
  simp [index, Nat.mod_eq_of_lt h]

private theorem idx_div {c t : ℕ} (h : t < G.width) : G.index c t / G.width = c := by
  rw [index, Nat.mul_comm c G.width, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h),
    Nat.div_eq_of_lt h, zero_add]

private theorem idx_lt {c t : ℕ} (h : c < G.cells) (ht : t < G.width) : G.index c t < G.size := by
  have hh := Nat.mul_le_mul_right G.width (show c + 1 ≤ G.cells by omega)
  rw [Nat.add_mul, one_mul] at hh
  unfold size start index
  omega

private theorem fence_lt {c t : ℕ} (hc : c ≤ G.cells) (ht : t < G.guard) :
    G.index c t < G.size := by
  have := Nat.mul_le_mul_right G.width hc
  unfold size start index
  omega

private theorem mark_lt {j : ℕ} (h : j < G.vars) : G.marker j < G.size := by
  have h₁ : j < G.cells := by unfold cells; omega
  have h₂ : G.guard + 1 < G.width := by unfold width slots; omega
  simpa [marker, start, index, Nat.add_right_comm] using G.idx_lt h₁ h₂

private theorem floor_next (c : ℕ) : G.floor (c + 1) = G.first c + 2 * G.slots - 2 := by
  simp only [floor, first, Nat.add_mul, one_mul, span, width, slots]
  omega

private theorem bound_eq : G.bound = G.size + G.slack := by
  simp [bound, size, start, index, floor, span, slack, Nat.mul_add]
  ac_rfl

private def delta (c s : ℕ) (b : Bool) := G.first c + 2 * s - (G.first s + 1 + b.toNat)

private theorem delta_add {c s : ℕ} (h : s < c) (b : Bool) :
    G.first s + 1 + b.toNat < G.first c + 2 * s ∧
      G.first s + 1 + b.toNat + G.delta c s b = G.first c + 2 * s := by
  have hh := Nat.mul_le_mul_right G.span (show s + 1 ≤ c by omega)
  rw [Nat.add_mul, one_mul] at hh
  have hg : 0 < G.guard := G.guard_pos
  have hs : 2 < G.span := by unfold span width slots; omega
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  simp only [delta, first, floor]
  omega

private def payload (l : Literals) (i c s : ℕ) : Expr :=
  if c < G.vars then if s < 2 then .label i else .offset i 1
  else if s < G.vars then
    match l (c - G.vars) s with
    | some b => .offset (G.marker s) (G.delta c s b)
    | none => .offset i 1
  else .offset i 1

private def instr (l : Literals) (i : ℕ) : Expr :=
  let t := i % G.width
  let c := i / G.width
  if t < G.guard then .constant (G.floor c + t + 1) else G.payload l i c (t - G.guard)

private theorem instr_guard (l : Literals) (c : ℕ) {t : ℕ} (ht : t < G.guard) :
    G.instr l (G.index c t) = .constant (G.floor c + t + 1) := by
  have h := ht.trans G.guard_lt_width
  simp [instr, G.idx_mod h, G.idx_div h, ht]

private theorem instr_payload (l : Literals) (c : ℕ) {s : ℕ} (hs : s < G.slots) :
    G.instr l (G.start c + s) = G.payload l (G.start c + s) c s := by
  have h : G.guard + s < G.width := by unfold width; omega
  have he : G.start c + s = G.index c (G.guard + s) := by simp [start, index]; omega
  rw [he]
  simp [instr, G.idx_mod h, G.idx_div h]

private def program (l : Literals) : List (ℕ × ℕ × ℕ) :=
  (List.range G.size).map fun i => (G.instr l i).encode

private theorem program_length (l : Literals) : (G.program l).length = G.size := by
  simp [program]

private theorem good (l : Literals) {i : ℕ} (hi : i < G.size) :
    IsAddressExpr G.size (G.instr l i).encode := by
  simp only [instr, payload]
  split
  · simp [Expr.encode, IsAddressExpr]
  split
  · split <;> simp [Expr.encode, IsAddressExpr, hi]
  · rename_i hc
    split
    · rename_i hs
      split
      · rename_i b _
        have hj := G.mark_lt hs
        have hδ := (G.delta_add (show i % G.width - G.guard < i / G.width by omega) b).1
        simpa [Expr.encode, IsAddressExpr, hj, delta] using Nat.sub_pos_of_lt hδ
      · simp [Expr.encode, IsAddressExpr, hi]
    · simp [Expr.encode, IsAddressExpr, hi]

private def instanceOf (l : Literals) : CodeGenerationWithAddressExpressionsInstance :=
  (G.program l, 1, 1, G.bound)

private theorem wellFormed (l : Literals) : WellFormed (G.instanceOf l) := by
  simp only [WellFormed, instanceOf, program_length]
  refine ⟨?_, by decide, by decide, ?_⟩
  · simp only [program, List.mem_map, List.mem_range]
    rintro e ⟨i, hi, rfl⟩
    exact G.good l hi
  · have := G.guard_pos
    unfold bound
    omega

private theorem value_eq (l : Literals) (F : ℕ → ℕ) (i : Fin (G.program l).length) :
    addressValue (G.program l) (fun j => F j.val) i = (G.instr l i.val).eval F := by
  have hi : i.val < G.size := by simpa [program_length] using i.isLt
  have he : (G.program l)[i] = (G.instr l i.val).encode := by
    change (G.program l)[i.val] = _
    simp [program]
  have hg := G.good l hi
  rw [← G.program_length l] at hg
  cases hd : G.instr l i.val with
  | label j =>
    have hj : j < (G.program l).length := by simpa [hd, Expr.encode, IsAddressExpr] using hg
    simp [addressValue, he, hd, Expr.encode, Expr.eval, hj]
  | offset j k =>
    have hj : j < (G.program l).length := by
      exact (by simpa [hd, Expr.encode, IsAddressExpr] using hg :
        j < (G.program l).length ∧ 0 < k).1
    simp [addressValue, he, hd, Expr.encode, Expr.eval, hj]
  | constant k => simp [addressValue, he, hd, Expr.encode, Expr.eval]

private def Fits (l : Literals) (F : ℕ → ℕ) : Prop :=
  1 ≤ F 0 ∧ F G.size = G.bound + 1 ∧
    ∀ i < G.size, F i + 1 ≤ F (i + 1) ∧
      (F i = (G.instr l i).eval F ∨ F i + 2 ≤ F (i + 1))

private theorem stride {F : ℕ → ℕ} {a n d : ℕ}
    (h : ∀ j < n, F (a + j) + d ≤ F (a + j + 1)) : F a + d * n ≤ F (a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih fun j hj => h j (by omega)
    have h₂ := h n (by omega)
    simp only [Nat.mul_succ, Nat.add_assoc] at h₂ ⊢
    omega

private theorem gap {l : Literals} {F : ℕ → ℕ} (h : G.Fits l F) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ G.size) : F a + (b - a) ≤ F b := by
  have h' := stride (a := a) (n := b - a) (d := 1)
    fun j hj => (h.2.2 (a + j) (by omega)).1
  rwa [one_mul, show a + (b - a) = b by omega] at h'

private theorem feasible_iff (l : Literals) :
    CodeGenerationWithAddressExpressionsFeasible (G.instanceOf l) ↔ ∃ F, G.Fits l F := by
  simp only [CodeGenerationWithAddressExpressionsFeasible, instanceOf, Nat.cast_one]
  constructor
  · rintro ⟨f, hrange, _, hmono, h⟩
    let F (i : ℕ) := if hi : i < (G.program l).length then f ⟨i, hi⟩ else G.bound + 1
    have hf (i : Fin (G.program l).length) : F i = f i := by
      cases i with | mk k hk => simp [F, hk]
    refine ⟨F, ?_, by simp [F, program_length], ?_⟩
    · unfold F
      split
      · exact (hrange _).1
      · omega
    · intro i hi
      let x : Fin (G.program l).length := ⟨i, by simpa [program_length] using hi⟩
      have he := G.value_eq l F x
      have he' : (fun j : Fin (G.program l).length => F j.val) = f := funext hf
      rw [he'] at he
      have hF : F i = f x := hf x
      have hx := h x
      rw [he, ← hF] at hx
      change (-1 < (F i : ℤ) - ((G.instr l i).eval F : ℤ) ∧
        (F i : ℤ) - ((G.instr l i).eval F : ℤ) < 1) ∨
          (F i + 1 ≤ G.bound ∧ F i + 1 ∉ Set.range f) at hx
      have hstep : F i + 1 ≤ F (i + 1) := by
        rw [hF]
        change f x + 1 ≤ (if hi : i + 1 < (G.program l).length then
          f ⟨i + 1, hi⟩ else G.bound + 1)
        split
        · refine hmono x ⟨i + 1, _⟩ (by change i < i + 1; omega)
        · exact Nat.succ_le_succ (hrange x).2
      refine ⟨hstep, ?_⟩
      rcases hx with hs | ⟨hm, hn⟩
      · exact Or.inl (by omega)
      · right
        by_contra! hn'
        have heq : F (i + 1) = F i + 1 := by omega
        change (if hi : i + 1 < (G.program l).length then
          f ⟨i + 1, hi⟩ else G.bound + 1) = F i + 1 at heq
        split at heq
        · exact hn ⟨_, heq⟩
        · change F i + 1 ≤ G.bound at hm
          omega
  · rintro ⟨F, hF⟩
    have hlen := G.program_length l
    let f (i : Fin (G.program l).length) := F i.val
    have hm : StrictMono f := by
      intro i j hij
      have h' := G.gap hF (a := i.val) (b := j.val)
        (Fin.le_of_lt hij) (by have := j.isLt; omega)
      change i.val < j.val at hij
      change F i.val < F j.val
      omega
    refine ⟨f, ?_, hm.injective, hm, ?_⟩
    · intro i
      have hi := i.isLt
      have h₁ := G.gap hF (a := 0) (b := i.val) (Nat.zero_le _) (by omega)
      have h₂ := G.gap hF (a := i.val) (b := G.size) (by omega) (by rfl)
      change 1 ≤ F i.val ∧ F i.val ≤ G.bound
      obtain ⟨h₀, hb, _⟩ := hF
      omega
    · intro i
      have hi := i.isLt
      have he := G.value_eq l F i
      dsimp only [f]
      rw [he]
      rcases (hF.2.2 i.val (by omega)).2 with hs | hl
      · left
        omega
      · right
        change F i.val + 1 ≤ G.bound ∧ F i.val + 1 ∉ Set.range f
        have h₁ := G.gap hF (a := i.val + 1) (b := G.size) (by omega) (by rfl)
        refine ⟨by have := hF.2.1; omega, ?_⟩
        rintro ⟨j, hj⟩
        change F j.val = F i.val + 1 at hj
        by_cases hj' : j.val ≤ i.val
        · have := G.gap hF hj' (by omega)
          omega
        · have h₂ := G.gap hF (a := i.val + 1) (b := j.val) (by omega)
            (by have := j.isLt; omega)
          omega

private theorem slot_lt {c s : ℕ} (hc : c < G.cells) (hs : s < G.slots) :
    G.start c + s < G.size := by
  change G.guard + c * G.width + s < G.size
  have h := G.idx_lt hc (t := G.guard + s) (by unfold width; omega)
  unfold index at h
  omega

private theorem start_next (c : ℕ) : G.start c + G.slots = G.index (c + 1) 0 := by
  rw [← G.index_next]
  simp [start, width, index, Nat.add_right_comm]

private theorem fence {l F} (h : G.Fits l F) {c : ℕ} (hc : c ≤ G.cells) :
    ∃ t < G.guard, F (G.index c t) = G.floor c + t + 1 := by
  by_contra! hf
  let a := G.index c 0
  have ha : a + G.guard ≤ G.size := by
    have hh := Nat.mul_le_mul_right G.width hc
    simp only [a, index, size, start, zero_add]
    omega
  have h₁ := G.gap h (a := 0) (b := a) (Nat.zero_le _) (by omega)
  have h₂ := G.gap h (a := a + G.guard) (b := G.size) ha le_rfl
  have h₃ := stride (F := F) (a := a) (n := G.guard) (d := 2) fun j hj => by
    have he : a + j = G.index c j := by simp [a, index, Nat.add_comm]
    have hh := (h.2.2 _ (G.fence_lt hc hj)).2
    rw [G.instr_guard l c hj] at hh
    exact he ▸ (hh.resolve_left (hf j hj))
  have := h.1
  have := h.2.1
  have := G.bound_eq
  unfold guard at h₃ ha h₂
  omega

private theorem cell_range {l F} (h : G.Fits l F) {c : ℕ} (hc : c < G.cells) :
    G.first c ≤ F (G.start c) ∧ F (G.start c + G.slots) ≤ G.first c + 2 * G.slots - 1 := by
  obtain ⟨s, hs, h₁⟩ := G.fence h hc.le
  obtain ⟨t, ht, h₂⟩ := G.fence h (show c + 1 ≤ G.cells by omega)
  have h₃ := G.gap h (a := G.index c s) (b := G.start c)
    (by unfold start index; omega) (by have := G.slot_lt hc (s := 0) (by simp [slots]); omega)
  rw [G.start_next]
  have h₄ := G.gap h (a := G.index (c + 1) 0) (b := G.index (c + 1) t)
    (by unfold index; omega) (G.fence_lt (by omega) ht).le
  unfold first
  rw [G.floor_next] at h₂
  simp only [start, index, first, Nat.zero_add] at h₁ h₂ h₃ h₄ ⊢
  have := G.guard_pos
  have : 0 < G.slots := by simp [slots]
  omega

private theorem marker_range {l F} (h : G.Fits l F) {c : ℕ} (hc : c < G.vars) :
    G.first c + 1 ≤ F (G.marker c) ∧ F (G.marker c) ≤ G.first c + 2 := by
  have hc' : c < G.cells := by unfold cells; omega
  obtain ⟨hl, hu⟩ := G.cell_range h hc'
  have h₁ := (h.2.2 _ (G.slot_lt hc' (s := 0) (by simp [slots]))).1
  have h₂ := (h.2.2 _ (G.slot_lt hc' (s := 1) (by simp [slots]))).1
  have h₃ := stride (F := F) (a := G.start c + 2) (n := G.vars) (d := 2) fun j hj => by
    have hj' : 2 + j < G.slots := by unfold slots; omega
    have hh := (h.2.2 _ (G.slot_lt hc' hj')).2
    rw [G.instr_payload l c hj'] at hh
    simpa only [payload, ite_eq_left hc, ite_eq_right (show ¬(2 + j < 2) by omega),
      Expr.eval, Nat.left_eq_add, Nat.one_ne_zero, false_or, Nat.add_assoc] using hh
  unfold marker slots at *
  have e : G.start c + 2 + G.vars = G.start c + (G.vars + 2) := by omega
  rw [e] at h₃
  change F (G.start c) + 1 ≤ F (G.start c + 1) at h₁
  change F (G.start c + 1) + 1 ≤ F (G.start c + 2) at h₂
  omega

private theorem clause_short {l F} {c s : ℕ} (hc : G.vars ≤ c) (hs : s < G.slots) :
    (G.instr l (G.start c + s)).eval F = G.first c + 2 * s ↔
      (∃ b, s < G.vars ∧ l (c - G.vars) s = some b ∧ F (G.marker s) = G.first s + 1 + b.toNat) ∨
        ((s ≥ G.vars ∨ l (c - G.vars) s = none) ∧ F (G.start c + s) + 1 = G.first c + 2 * s) := by
  rw [G.instr_payload l c hs]
  simp only [payload, ite_eq_right (not_lt.mpr hc)]
  by_cases hv : s < G.vars
  · cases hl : l (c - G.vars) s with
    | none => simp [hv, Expr.eval]
    | some b =>
      simp [hv, Expr.eval]
      have := (G.delta_add (show s < c by omega) b).2
      omega
  · simp [hv, Expr.eval, Nat.le_of_not_gt hv]

private def Satisfied (l : Literals) (a : ℕ → Bool) : Prop :=
  ∀ c < G.clauses, ∃ s < G.vars, l c s = some (a s)

private theorem sound {l F} (h : G.Fits l F) :
    ∃ a, G.Satisfied l a := by
  let a s := decide (F (G.marker s) = G.first s + 2)
  have ha {s : ℕ} (hs : s < G.vars) : F (G.marker s) = G.first s + 1 + (a s).toNat := by
    obtain ⟨hl, hu⟩ := G.marker_range h hs
    by_cases hh : F (G.marker s) = G.first s + 2
    · simp [a, hh]
    · simp [a, hh]
      omega
  refine ⟨a, fun j hj => ?_⟩
  by_contra! hn
  let c := G.vars + j
  have hc : c < G.cells := by unfold c cells; omega
  have hcv : G.vars ≤ c := by unfold c; omega
  have hsub : c - G.vars = j := by unfold c; omega
  obtain ⟨hl, hu⟩ := G.cell_range h hc
  have walk (s : ℕ) (hs : s ≤ G.slots) : G.first c + 2 * s ≤ F (G.start c + s) := by
    induction s with
    | zero => simpa using hl
    | succ s ih =>
      have hs' : s < G.slots := by omega
      have hmin := ih hs'.le
      rw [← Nat.add_assoc]
      obtain ⟨h₁, h₂⟩ := h.2.2 _ (G.slot_lt hc hs')
      rcases h₂ with he | h₂
      · have hne : F (G.start c + s) ≠ G.first c + 2 * s := by
          intro hEq
          rcases (G.clause_short (l := l) (F := F) hcv hs').mp (he.symm.trans hEq) with
            ⟨b, hsv, hb, hm⟩ | ⟨_, hm⟩
          · rw [hsub] at hb
            have hh := ha hsv
            have hba : b = a s := by cases b <;> cases hq : a s <;> simp_all
            exact hn s hsv (hba ▸ hb)
          · omega
        omega
      · omega
  have := walk G.slots le_rfl
  have hp : 0 < G.slots := by simp [slots]
  omega

private def layout (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  let c := i / G.width
  let t := i % G.width
  if t < G.guard then G.floor c + t + 1
  else G.first c + 2 * (t - G.guard) - (if p c < t - G.guard then 1 else 0)

private theorem layout_guard (p : ℕ → ℕ) (c : ℕ) {t : ℕ} (ht : t ≤ G.guard) :
    G.layout p (G.index c t) = G.floor c + t + 1 := by
  have hw : t < G.width := ht.trans_lt G.guard_lt_width
  rcases ht.lt_or_eq with h | rfl
  · simp [layout, G.idx_mod hw, G.idx_div hw, h]
  · simp [layout, G.idx_mod hw, G.idx_div hw, first]

private theorem layout_slot (p : ℕ → ℕ) (c : ℕ) {s : ℕ} (hs : s ≤ G.slots)
    (hp : s = G.slots → p c < G.slots) :
    G.layout p (G.start c + s) = G.first c + 2 * s - (if p c < s then 1 else 0) := by
  rcases hs.lt_or_eq with h | rfl
  · have hi : G.start c + s = G.index c (G.guard + s) := by simp [start, index]; omega
    have hw : G.guard + s < G.width := by unfold width; omega
    rw [hi]
    simp [layout, G.idx_mod hw, G.idx_div hw]
  · rw [G.start_next, G.layout_guard p (c + 1) (Nat.zero_le _), G.floor_next, ite_eq_left (hp rfl)]
    unfold slots
    omega

private theorem marker_layout {p : ℕ → ℕ} {a : ℕ → Bool} {s : ℕ}
    (hp : p s = (a s).toNat) :
    G.layout p (G.marker s) = G.first s + 1 + (a s).toNat := by
  rw [marker, G.layout_slot p s (s := 1) (by simp [slots]) (by simp [slots]), hp]
  cases a s <;> simp

private theorem complete {l a} (h : G.Satisfied l a) : ∃ F, G.Fits l F := by
  classical
  let p (c : ℕ) := if c < G.vars then (a c).toNat else
    if hc : c - G.vars < G.clauses then (h _ hc).choose else 0
  have pvar {c : ℕ} (hc : c < G.vars) : p c = (a c).toNat := by simp [p, hc]
  have pcls {c : ℕ} (hc : c < G.cells) (hv : G.vars ≤ c) :
      p c < G.vars ∧ l (c - G.vars) (p c) = some (a (p c)) := by
    have hh : c - G.vars < G.clauses := by unfold cells at hc; omega
    simpa [p, not_lt.mpr hv, hh] using (h _ hh).choose_spec
  have p_lt {c : ℕ} (hc : c < G.cells) : p c < G.slots := by
    unfold slots
    by_cases hv : c < G.vars
    · rw [pvar hv]
      cases a c <;> simp
    · have := (pcls hc (by omega)).1
      omega
  refine ⟨G.layout p, ?_, ?_, ?_⟩
  · have h₀ := G.layout_guard p 0 (t := 0) (Nat.zero_le _)
    simpa only [index, floor, Nat.zero_mul, Nat.zero_add] using h₀.ge
  · exact G.layout_guard p G.cells le_rfl
  · intro i hi
    let c := i / G.width
    let t := i % G.width
    have hw : t < G.width := Nat.mod_lt _ (G.guard_pos.trans G.guard_lt_width)
    have he : G.index c t = i := by
      simpa only [index, Nat.mul_comm, c, t] using Nat.mod_add_div i G.width
    rw [← he]
    by_cases ht : t < G.guard
    · have hnext : G.index c t + 1 = G.index c (t + 1) := by simp [index]; omega
      rw [hnext, G.layout_guard p c ht.le, G.layout_guard p c (by omega), G.instr_guard l c ht]
      exact ⟨by omega, Or.inl rfl⟩
    · let s := t - G.guard
      have hs : s < G.slots := by unfold width at hw; unfold s; omega
      have hc : c < G.cells := by
        rw [← he] at hi
        by_contra! hh
        have := Nat.mul_le_mul_right G.width hh
        simp only [index, size, start] at hi
        omega
      have his : G.index c t = G.start c + s := by simp only [index, start, s]; omega
      have hn : G.start c + s + 1 = G.start c + (s + 1) := by omega
      have hS := G.layout_slot p c hs.le (by omega)
      have hN := G.layout_slot p c (s := s + 1) (by omega) (fun _ => p_lt hc)
      rw [his, hn]
      refine ⟨by rw [hS, hN]; split <;> split <;> omega, ?_⟩
      by_cases hp : p c = s
      · left
        have ha : G.layout p (G.start c + s) = G.first c + 2 * s := by simp [hS, hp]
        by_cases hv : c < G.vars
        · have h2 : s < 2 := by rw [← hp, pvar hv]; cases a c <;> decide
          rw [G.instr_payload l c hs]
          simp [payload, hv, h2, Expr.eval]
        · obtain ⟨hsv, hb⟩ := pcls hc (by omega)
          rw [hp] at hsv hb
          rw [ha]
          symm
          exact (G.clause_short (l := l) (F := G.layout p) (by omega) hs).mpr
            (Or.inl ⟨a s, hsv, hb, G.marker_layout (pvar hsv)⟩)
      · right
        rw [hS, hN]
        split <;> split <;> omega

end Grid

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open Computability (encodeNat decodeNat decode_encodeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private def quoteBits (w : Bits) : Bits := w.flatMap fun b => [true, b]
private def encodeRow (c : DenseSAT.Clause) : Bits := c.flatMap DenseSAT.encodeSlot

private def scanSlot : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some a, b => (none, if !a && !b then [false] else [true, a, true, b])

private def table := scan scanSlot (fun _ => [false]) none

private theorem table_spec (w : Bits) (cur : DenseSAT.Clause) :
    ∃ tail, quoteBits (encodeRow cur.reverse) ++ table w =
      (((DenseSAT.decodeAux w cur).map encodeRow ++ [tail]).map delimit).flatten := by
  have close (p : Bits) : quoteBits p ++ [false] = delimit p := by
    induction p with
    | nil => rfl
    | cons b p ih =>
      change true :: b :: (quoteBits p ++ [false]) = true :: b :: delimit p
      rw [ih]
  have push (b : Option Bool) (c : DenseSAT.Clause) :
      quoteBits (encodeRow (b :: c).reverse) =
        quoteBits (encodeRow c.reverse) ++ quoteBits (DenseSAT.encodeSlot b) := by
    simp [quoteBits, encodeRow]
  match w with
  | false :: false :: r =>
    obtain ⟨tail, ht⟩ := table_spec r []
    have hr : table r = _ := ht
    refine ⟨tail, ?_⟩
    change quoteBits (encodeRow cur.reverse) ++ ([false] ++ table r) = _
    rw [← List.append_assoc, close, hr]
    simp [DenseSAT.decodeAux]
  | false :: true :: r =>
    obtain ⟨tail, ht⟩ := table_spec r (none :: cur)
    refine ⟨tail, ?_⟩
    change quoteBits (encodeRow cur.reverse) ++ (quoteBits (DenseSAT.encodeSlot none) ++
      table r) =
        (((DenseSAT.decodeAux r (none :: cur)).map encodeRow ++ [tail]).map delimit).flatten
    simpa only [push, List.append_assoc] using ht
  | true :: s :: r =>
    obtain ⟨tail, ht⟩ := table_spec r (some (!s) :: cur)
    refine ⟨tail, ?_⟩
    have h : table (true :: s :: r) = quoteBits (DenseSAT.encodeSlot (some (!s))) ++
        table r := by cases s <;> rfl
    rw [h, DenseSAT.decodeAux]
    simpa only [push, List.append_assoc] using ht
  | [] => exact ⟨encodeRow cur.reverse, by simpa [table, scan, DenseSAT.decodeAux] using close _⟩
  | [b] => exact ⟨encodeRow cur.reverse,
      by simpa [table, scan, scanSlot, DenseSAT.decodeAux] using close _⟩

private theorem table_poly : IsPolyTime table := polyScan _ _ _

private theorem clause_count_poly : PolyCount (fun w => (DenseSAT.decodeCNF w).length) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  convert PolyCount.length (table_poly.comp (hm.comp polyTail)) using 2 with w
  obtain ⟨tail, ht⟩ := table_spec w []
  have ht' : table w = (((DenseSAT.decodeCNF w).map encodeRow ++ [tail]).map delimit).flatten := ht
  simp only [Function.comp_apply, ht', frameMarks_frames, List.length_tail,
    List.length_replicate, List.length_append, List.length_map, List.length_singleton,
    Nat.add_sub_cancel]

private def rawRow (w : Bits) (j : ℕ) : Bits := frameAt (encodeNat j) (table w)

private theorem rawRow_eq {w : Bits} {j : ℕ} {c : DenseSAT.Clause}
    (hc : (DenseSAT.decodeCNF w)[j]? = some c) : rawRow w j = encodeRow c := by
  obtain ⟨tail, ht⟩ := table_spec w []
  have ht' : table w = (((DenseSAT.decodeCNF w).map encodeRow ++ [tail]).map delimit).flatten := ht
  have hj : j < ((DenseSAT.decodeCNF w).map encodeRow).length := by
    simpa using (List.getElem?_eq_some_iff.mp hc).1
  simp only [rawRow, ht', frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat,
    List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getElem?_map, hc,
    Option.map_some, Option.getD_some]

private def literalAt (row : Bits) (s : ℕ) : Option Bool :=
  if row.getD (2 * s) false then some (!(row.getD (2 * s + 1) false)) else none

private theorem literalAt_eq (c : DenseSAT.Clause) (s : ℕ) :
    literalAt (encodeRow c) s = c[s]?.join := by
  induction c generalizing s with
  | nil => simp [literalAt, encodeRow]
  | cons b c ih =>
    cases s with
    | zero => cases b <;> simp [literalAt, encodeRow, DenseSAT.encodeSlot]
    | succ s =>
      have dropPair (x y : Bool) : literalAt (x :: y :: encodeRow c) (s + 1) =
          literalAt (encodeRow c) s := by
        unfold literalAt
        rw [show 2 * (s + 1) = 2 * s + 2 by omega,
          show 2 * s + 2 + 1 = (2 * s + 1) + 2 by omega]
        rfl
      cases b with
      | none => exact (dropPair false true).trans (ih s)
      | some b => exact (dropPair true (!b)).trans (ih s)

private def grid (w : Bits) : Grid := ⟨w.length, (DenseSAT.decodeCNF w).length⟩
private def literals (w : Bits) : Literals := fun j s => literalAt (rawRow w j) s

private theorem dense_iff (w : Bits) :
    DenseSAT.SAT w ↔ ∃ a, (grid w).Satisfied (literals w) a := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun s => a.getD s false, fun j hj => ?_⟩
    have h' : j < (DenseSAT.decodeCNF w).length := hj
    obtain ⟨s, b, hs, hb⟩ := ha _ (List.getElem_mem h')
    have hs' := (List.getElem?_eq_some_iff.mp hs).1
    have hl := DenseSAT.length_le_of_mem_decodeAux w [] _ (List.getElem_mem h')
    refine ⟨s, by simp only [grid, List.length_nil, zero_add] at hl ⊢; omega, ?_⟩
    simp [literals, rawRow_eq (List.getElem?_eq_getElem h'), literalAt_eq,
      List.getD_eq_getElem?_getD, hs, hb]
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn fun j : Fin w.length => a j, fun c hc => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨s, hs, hb⟩ := ha j (List.getElem?_eq_some_iff.mp hj).1
    rw [literals, rawRow_eq hj, literalAt_eq] at hb
    have hs' : s < w.length := hs
    refine ⟨s, a s, ?_, ?_⟩
    · cases h : c[s]? <;> simp_all
    · simp [hs']

private def reduceDense (w : Bits) : Bits := bitEncode ((grid w).instanceOf (literals w))

private theorem reduceDense_correct (w : Bits) :
    DenseSAT.denseSatDec w = codeGenerationWithAddressExpressionsDec (reduceDense w) := by
  rw [Bool.eq_iff_iff]
  simp only [DenseSAT.denseSatDec, codeGenerationWithAddressExpressionsDec, reduceDense,
    bitDecode_bitEncode, decide_eq_true_eq, (grid w).wellFormed (literals w), true_and,
    (grid w).feasible_iff]
  exact (dense_iff w).trans ⟨fun ⟨_, ha⟩ => (grid w).complete ha,
    fun ⟨_, hf⟩ => (grid w).sound hf⟩

private abbrev Binary (g : Bits → ℕ) := IsPolyTime (fun x => encodeNat (g x))

private theorem binary_count {g : Bits → ℕ} (hg : PolyCount g) : Binary g := hg.binary

private theorem binary_op {β : Type} [BitstringEncoding β] {op : ℕ × ℕ → β}
    (h : PolyRaw op) {a b : Bits → ℕ} (ha : Binary a) (hb : Binary b) :
    IsPolyTime (fun x => bitEncode (op (a x, b x))) := by
  obtain ⟨f, hf, he⟩ := h
  have h := (polyPack ha hb).comp hf
  have eq : f ∘ (fun x => delimit (encodeNat (a x)) ++ encodeNat (b x)) =
      (fun x => bitEncode (op (a x, b x))) := funext fun x => he (a x, b x)
  exact eq ▸ h

private theorem dimensions {w : Bits → Bits} (hw : IsPolyTime w) :
    PolyCount (fun x => (grid (w x)).guard) ∧ PolyCount (fun x => (grid (w x)).width) ∧
      PolyCount (fun x => (grid (w x)).span) ∧ PolyCount (fun x => (grid (w x)).size) ∧
        PolyCount (fun x => (grid (w x)).bound) := by
  have hn : PolyCount (fun x => (grid (w x)).vars) := PolyCount.length hw
  have hm : PolyCount (fun x => (grid (w x)).clauses) := hw.comp clause_count_poly
  have h₁ : PolyCount (fun _ => 1) := PolyCount.const 1
  have h₂ : PolyCount (fun _ => 2) := PolyCount.const 2
  have hc := hn.add hm
  have hg : PolyCount (fun x => (grid (w x)).guard) := ((hc.mul (hn.add h₁)).add h₁)
  have hi : PolyCount (fun x => (grid (w x)).width) := hg.add (hn.add h₂)
  have ha : PolyCount (fun x => (grid (w x)).span) := hi.add (hn.add h₁)
  exact ⟨hg, hi, ha, hg.add (hc.mul hi), (hc.mul ha).add hg⟩

private theorem getD_poly {v : Bits → Bits} {k : Bits → ℕ} (hv : IsPolyTime v) (hk : Binary k) :
    IsPolyTime (fun x => (v x).getD (k x) false) := by
  have h := (PolyRaw.dropTakeOne (β := Bool)).comp (PolyRaw.of_bits (polyHead polyId))
  obtain ⟨f, hf, he⟩ := h
  have hinput : IsPolyTime (fun x => bitEncode (v x, k x)) := polyPack (hv.comp polyEncode) hk
  have hp := polyHead (hinput.comp hf)
  simpa [Function.comp_apply, he, PolyRaw.encode_bool, List.headD_eq_head?_getD,
    List.head?_eq_getElem?, List.getElem?_take, List.getElem?_drop, List.getD_eq_getElem?_getD]
      using hp

private theorem emitLiteral (row : Bits) (s i k : ℕ) (d : Bool → ℕ) :
    bitEncode (match literalAt row s with
      | some b => Expr.offset k (d b)
      | none => Expr.offset i 1).encode =
    (if row.getD (2 * s) false then
      if row.getD (2 * s + 1) false then bitEncode (1, k, d false) else bitEncode (1, k, d true)
    else bitEncode (1, i, 1)) := by
  unfold literalAt
  cases h : row.getD (2 * s) false <;> cases h' : row.getD (2 * s + 1) false <;> rfl

private theorem encode_instr_poly {w : Bits → Bits} {i : Bits → ℕ}
    (hw : IsPolyTime w) (hi : Binary i) :
    IsPolyTime (fun x => bitEncode (((grid (w x)).instr (literals (w x)) (i x)).encode)) := by
  let g x := grid (w x)
  let c x := i x / (g x).width
  let t x := i x % (g x).width
  let s x := t x - (g x).guard
  have add {a b : Bits → ℕ} (ha : Binary a) (hb : Binary b) :
      Binary (fun x => a x + b x) := binary_op natAdd_raw ha hb
  have mul {a b : Bits → ℕ} (ha : Binary a) (hb : Binary b) :
      Binary (fun x => a x * b x) := binary_op natMul_raw ha hb
  have sub {a b : Bits → ℕ} (ha : Binary a) (hb : Binary b) :
      Binary (fun x => a x - b x) := binary_op natSub_raw ha hb
  have lt {a b : Bits → ℕ} (ha : Binary a) (hb : Binary b) :
      IsPolyTime (fun x => decide (a x < b x)) := by
    simpa only [decode_encodeNat] using polyNatLt ha hb
  have num (n : ℕ) : Binary (fun _ => n) := polyConst _
  obtain ⟨hG, hW, hA, _, _⟩ := dimensions hw
  have hvars : Binary (fun x => (g x).vars) := binary_count (PolyCount.length hw)
  have hguard := binary_count hG
  have hwidth := binary_count hW
  have hspan := binary_count hA
  have hc : Binary c := binary_op natDiv_raw hi hwidth
  have ht : Binary t := binary_op natMod_raw hi hwidth
  have hs : Binary s := sub ht hguard
  have base {v : Bits → ℕ} (hv : Binary v) : Binary (fun x => (g x).floor (v x)) := mul hv hspan
  have first {v : Bits → ℕ} (hv : Binary v) : Binary (fun x => (g x).first (v x)) :=
    add (add (base hv) hguard) (num 1)
  have marker : Binary (fun x => (g x).marker (s x)) :=
    add (add hguard (mul hs hwidth)) (num 1)
  have delta (b : Bool) : Binary (fun x => (g x).delta (c x) (s x) b) :=
    sub (add (first hc) (mul (num 2) hs)) (add (add (first hs) (num 1)) (num b.toNat))
  have row : IsPolyTime (fun x => rawRow (w x) (c x - (g x).vars)) :=
    polyFrameAt (sub hc hvars) (hw.comp table_poly)
  have occurs := getD_poly row (mul (num 2) hs)
  have sign := getD_poly row (add (mul (num 2) hs) (num 1))
  have triple {a b d : Bits → ℕ} (ha : Binary a) (hb : Binary b) (hd : Binary d) :
      IsPolyTime (fun x => bitEncode (a x, b x, d x)) := polyPack ha (polyPack hb hd)
  have hlong := triple (num 1) hi (num 1)
  have hlabel := triple (num 0) hi (num 0)
  have hpin := triple (num 3) (num 0) (add (add (base hc) ht) (num 1))
  have hlit := polyIte occurs (polyIte sign (triple (num 1) marker (delta false))
    (triple (num 1) marker (delta true))) hlong
  have h := polyIte (lt ht hguard) hpin (polyIte (lt hc hvars)
    (polyIte (lt hs (num 2)) hlabel hlong) (polyIte (lt hs hvars) hlit hlong))
  convert h using 2 with x
  simp only [Grid.instr, Grid.payload, literals, c, s, t, g, decide_eq_true_eq]
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · exact emitLiteral _ _ _ _ _
      · rfl

private theorem reduceDense_poly : IsPolyTime reduceDense := by
  obtain ⟨_, _, _, hsize, hbound⟩ := dimensions polyId
  have hidx := binary_count (PolyCount.length polyFirstFrame)
  have hinstr := (encode_instr_poly polyAfterFrame hidx).comp polyDelimit
  let entry (w : Bits) (i : ℕ) :=
    delimit (bitEncode (((grid w).instr (literals w) i).encode))
  have hprogram := polyFlatMapRange (f := entry) hsize hinstr
  have encodeProgram (w : Bits) : bitEncode ((grid w).program (literals w)) =
      (List.range (grid w).size).flatMap (entry w) := by
    rw [Grid.program, PolyRaw.encode_list, List.flatMap_def]
    simp only [List.map_map, Function.comp_def, entry]
  unfold reduceDense
  simp only [Grid.instanceOf, PolyRaw.encode_pair, encodeProgram]
  exact polyPack hprogram (polyPack (polyConst (encodeNat 1))
    (polyPack (polyConst (encodeNat 1)) hbound.binary))

/-- **3SAT reduces to CODE GENERATION WITH ADDRESS EXPRESSIONS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO7]; Szymanski (1978). -/
public theorem sat3Dec_polyManyOneRed_codeGenerationWithAddressExpressions :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec codeGenerationWithAddressExpressionsDec := by
  exact (CookLevin.Hardness.denseSatDec_npHard _ Karp.sat3Dec_npComplete.1).trans
    ⟨reduceDense, reduceDense_poly, reduceDense_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions
