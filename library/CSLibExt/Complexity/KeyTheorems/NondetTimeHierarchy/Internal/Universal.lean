/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.NondetTimeHierarchy.Internal.Transcript
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Decidability.PCPBinary

/-! # The universal program -/

noncomputable section

namespace Cslib.Complexity.NondetTimeHierarchy.Internal

open scoped Computability
open _root_.Turing
open Cslib.Complexity.Classes

/-! ### Reading descriptions -/

public theorem uno_append_inj {a b : ℕ} {v w : List Bool} (h : uno a ++ v = uno b ++ w) :
    a = b ∧ v = w :=
  Decidability.Post.eq_of_replicate_true_append (by simpa [uno] using h)

theorem unary_prefix {ns bs : List ℕ} {v : List Bool} {m : ℕ}
    (h : unary ns ++ v = unary bs ++ List.replicate m true) : ∃ cs, bs = ns ++ cs := by
  induction ns generalizing bs with
  | nil => exact ⟨bs, rfl⟩
  | cons n ns ih => cases bs with
    | nil =>
      have h1 : false ∈ unary (n :: ns) ++ v := by simp [unary, uno]
      rw [h] at h1
      simp [unary] at h1
    | cons b bs =>
      have h1 : uno n ++ (unary ns ++ v) = uno b ++ (unary bs ++ List.replicate m true) := by
        simpa [unary] using h
      obtain ⟨rfl, h2⟩ := uno_append_inj h1
      obtain ⟨cs, rfl⟩ := ih h2
      exact ⟨cs, rfl⟩

-- A table of columns, each with the flag that says whether it is a last column.
public abbrev Table := List (Bool × List Tile)

-- The codes of the letters of a table, followed by `n` zeros.
def tableCodes (tbl : Table) (n : ℕ) : List ℕ :=
  (tbl.map fun d ↦ (colLtrs d.1 d.2).map Ltr.code).flatten ++ List.replicate n 0

theorem map_tile_sep_inj {c c' : List Tile} {v w : List ℕ}
    (h : c.map (Ltr.code ∘ .tile) ++ Ltr.sep.code :: v =
      c'.map (Ltr.code ∘ .tile) ++ Ltr.sep.code :: w) : c = c' := by
  induction c generalizing c' with
  | nil => cases c' with
    | nil => rfl
    | cons t c' => simpa using Ltr.code_injective (List.cons.inj h).1
  | cons t c ih => cases c' with
    | nil => simpa using Ltr.code_injective (List.cons.inj h).1
    | cons t' c' =>
      obtain ⟨h1, h2⟩ := List.cons.inj h
      rw [ih h2, Ltr.tile.inj (Ltr.code_injective h1)]

theorem mem_table_of_codes {tbl : Table} {n : ℕ} {ns w : List ℕ} {b : Bool} {c : List Tile}
    (h : tableCodes tbl n = ns ++ ((colLtrs b c).map Ltr.code ++ w)) : (b, c) ∈ tbl := by
  have hcol : ∀ (b : Bool) (c : List Tile), (colLtrs b c).map Ltr.code =
      (Ltr.tag b).code :: (c.map (Ltr.code ∘ .tile) ++ [Ltr.sep.code]) := by
    simp [colLtrs]
  induction tbl generalizing ns with
  | nil =>
    have h1 : (Ltr.tag b).code ∈ tableCodes [] n := by rw [h, hcol]; simp
    have h2 : (Ltr.tag b).code = 0 := List.eq_of_mem_replicate (n := n) h1
    simp only [Ltr.code] at h2
    omega
  | cons d tbl ih =>
    obtain ⟨b', c'⟩ := d
    have h1 : (Ltr.tag b').code :: (c'.map (Ltr.code ∘ .tile) ++ Ltr.sep.code :: tableCodes tbl n) =
        ns ++ (Ltr.tag b).code :: (c.map (Ltr.code ∘ .tile) ++ Ltr.sep.code :: w) := by
      rw [hcol] at h
      simpa [tableCodes, hcol] using h
    cases ns with
    | nil =>
      obtain ⟨h2, h3⟩ := List.cons.inj h1
      obtain rfl : b' = b := Ltr.tag.inj (Ltr.code_injective h2)
      rw [map_tile_sep_inj h3]
      exact List.mem_cons_self
    | cons n₀ ns =>
      obtain ⟨-, h2⟩ := List.cons.inj h1
      have h3 : (Ltr.tag b).code ∉ c'.map (Ltr.code ∘ .tile) ++ [Ltr.sep.code] := by
        simp only [List.mem_append, List.mem_map, Function.comp_apply, List.mem_singleton, not_or,
          not_exists, not_and]
        exact ⟨fun t _ h ↦ by simpa using Ltr.code_injective h,
          fun h ↦ by simpa using Ltr.code_injective h⟩
      have h4 : (c'.map (Ltr.code ∘ .tile) ++ [Ltr.sep.code]) ++ tableCodes tbl n =
          ns ++ (Ltr.tag b).code :: (c.map (Ltr.code ∘ .tile) ++ Ltr.sep.code :: w) := by
        simpa using h2
      refine List.mem_cons_of_mem _ ?_
      rcases List.append_eq_append_iff.mp h4 with ⟨as, h5, h6⟩ | ⟨bs, h5, h6⟩
      · exact ih (ns := as) (by rw [h6, hcol]; simp)
      · cases bs with
        | nil => exact ih (ns := []) (by rw [hcol]; simpa using h6.symm)
        | cons t bs =>
          obtain ⟨rfl, -⟩ := List.cons.inj h6
          exact absurd (h5 ▸ List.mem_append_right _ List.mem_cons_self) h3

-- The word that describes a table: the letters of its columns, followed by `n` zeros.
public def describe (tbl : Table) (n : ℕ) : List Bool := unary (tableCodes tbl n)

theorem unary_append (ns ms : List ℕ) : unary (ns ++ ms) = unary ns ++ unary ms := by
  simp [unary]

public theorem describe_succ (tbl : Table) (n : ℕ) :
    describe tbl (n + 1) = describe tbl n ++ [false] := by
  rw [describe, describe, tableCodes, tableCodes, List.replicate_succ', ← List.append_assoc,
    unary_append]
  rfl

public theorem le_length_describe (tbl : Table) (n : ℕ) : n ≤ (describe tbl n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [describe_succ, List.length_append]; exact Nat.add_le_add_right ih 1

-- The columns that a description followed by ones contains are the columns of the table.
theorem hasCol_describe {tbl : Table} {n m k : ℕ} {b : Bool} {c : List Tile}
    (h : HasCol (describe tbl n ++ List.replicate m true) b c k) : (b, c) ∈ tbl := by
  obtain ⟨ns, v, h, -⟩ := h
  have h1 : unary (ns ++ (colLtrs b c).map Ltr.code) ++ v =
      unary (tableCodes tbl n) ++ List.replicate m true := by
    rw [unary_append, List.append_assoc]
    exact h.symm
  obtain ⟨w, hw⟩ := unary_prefix h1
  exact mem_table_of_codes (hw.trans (List.append_assoc _ _ _))

theorem exists_hasCol {tbl : Table} {b : Bool} {c : List Tile} (h : (b, c) ∈ tbl) (n m : ℕ) :
    ∃ k ≤ (describe tbl 0).length, HasCol (describe tbl n ++ List.replicate m true) b c k := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem h
  refine ⟨_, ?_, (l.map fun d ↦ (colLtrs d.1 d.2).map Ltr.code).flatten, unary (tableCodes r n) ++
    List.replicate m true, ?_, rfl⟩
  · simp only [describe, tableCodes, List.map_append, List.flatten_append, unary_append,
      List.map_cons, List.flatten_cons, List.length_append, ltrs]
    omega
  · simp only [describe, tableCodes, List.map_append, List.flatten_append, unary_append,
      List.map_cons, List.flatten_cons, List.append_assoc, ltrs]

/-! ### The universal program -/

variable {σ ι : Type} [DecidableEq ι] {Z A F S : ι} {s t : Store ι (Sym σ)}

public theorem tp_bits (x : List Bool) : tp [] (bits x) = (obT (tapeOfList x) : ℤ → Sym σ) := by
  funext z
  rcases z with n | n
  · change (bits x).getD n default = ob x[n]?
    rw [List.getD_eq_getElem?_getD, bits, List.getElem?_map]
    cases x[n]? <;> rfl
  · rfl

-- Write `true` at the end of the word on tape `Z`.
def appendOne (Z : ι) : Language (Letter ι (Sym σ)) :=
  loop Z (· ≠ default) 1 (on Z fun y ↦ match y with
    | .blank => some (.bit true, -1)
    | _ => none) * rewind Z

theorem det_appendOne {x : List Bool} (hs : s Z = tp [] (bits x)) :
    Det (appendOne Z) (2 * x.length + 2) s
      (Function.update s Z (tp [] (bits (x ++ [true])))) := by
  have hx : ∀ y ∈ (bits x : List (Sym σ)).reverse, y ≠ default := fun y hy ↦
    bits_ne_blank x y (List.mem_reverse.mp hy)
  have h1 : fire (on Z fun y ↦ match y with
      | .blank => some (.bit true, -1)
      | _ => none) (Function.update s Z (tp ((bits x).reverse ++ []) [])) =
      some (Function.update s Z (tl (bits x).reverse [.bit true])) := by
    rw [fire_on, Function.update_self, tp_zero, List.append_nil]
    simp only [List.headD_nil, default_sym, Option.map_some, Function.update_idem, put_tp_left,
      List.tail_nil]
  have h2 : ∀ t, _ := fun t ↦ loop_right (t := t) (s := s) (l := []) (u := bits x) (r := [])
    (p := (· ≠ default)) (by simpa using hs) (bits_ne_blank x) (by simp)
    (ℓ := on Z fun y ↦ match y with
      | .blank => some (.bit true, -1)
      | _ => none) (fun s t h h' ↦ by
        rw [fire_on] at h
        cases h0 : s Z 0 <;> simp_all [default_sym])
  have h3 := det_rewind (i := Z) (s := Function.update s Z (tl (bits x).reverse [.bit true]))
    (Function.update_self _ _ _) hx
  rw [Function.update_idem, List.reverse_reverse, show bits x ++ [.bit true] =
    (bits (x ++ [true]) : List (Sym σ)) by simp [bits]] at h3
  constructor
  · intro t h
    obtain ⟨u, h4, h5⟩ := run_mul.mp h
    obtain rfl := Option.some.inj (h1.symm.trans ((h2 u).1 h4))
    exact h3.1 t h5
  · refine (((h2 _).2 h1).mul h3.2).mono ?_
    simp [bits]
    omega

-- Mark the cell left of the head of the blank tape `F`.
public def setFlag (F : ι) : Language (Letter ι (Sym σ)) :=
  word [on F fun y ↦ some (y, -1), on F fun _ ↦ some (.bit true, 1)]

public theorem isRegular_setFlag (F : ι) : (setFlag F : Language (Letter ι (Sym σ))).IsRegular :=
  isRegular_word _

public theorem det_setFlag (hs : s F = tp [] []) :
    Det (setFlag F) 2 s (Function.update s F (obT flagTape)) := by
  have h : exec [on F fun y ↦ some (y, -1), on F fun _ ↦ some (.bit true, 1)] s =
      some (Function.update s F (obT flagTape)) := by
    simp only [exec, fire_on, Option.map_some, Option.bind_some, Function.update_self,
      Function.update_idem]
    congr 2
    rw [hs, tp_nil]
    funext z
    simp only [put, obT, flagTape, Function.update_apply, SignType.coe_one, SignType.coe_neg_one,
      default_sym]
    split_ifs <;> first | rfl | omega
  exact ⟨fun t ht ↦ (Option.some.inj (h.symm.trans (run_word.mp ht))).symm,
    (run_word.mpr h).runIn_word⟩

-- The universal program: on a word `x` that contains a table of columns, it guesses a transcript
-- and checks that it fits on the tapes of the word `x ++ [true]`.
public def universal (Z A F S : ι) : Language (Letter ι (Sym σ)) :=
  appendOne Z * (setFlag F * (guess Z A * (goBack A * (pass A Z * (pass A F *
    ((pass A S)∗ * allUsed A))))))

public theorem isRegular_universal (Z A F S : ι) :
    (universal Z A F S : Language (Letter ι (Sym σ))).IsRegular := by
  have h1 : (appendOne Z : Language (Letter ι (Sym σ))).IsRegular :=
    Language.IsRegular.mul (isRegular_loop _ _ _ _) (isRegular_rewind _)
  have h2 : ((pass A S)∗ * allUsed A : Language (Letter ι (Sym σ))).IsRegular :=
    Language.IsRegular.mul (Language.IsRegular.kstar (isRegular_pass _ _)) (isRegular_allUsed _)
  exact Language.IsRegular.mul h1 (Language.IsRegular.mul (isRegular_setFlag _)
    (Language.IsRegular.mul (isRegular_guess _ _) (Language.IsRegular.mul (isRegular_goBack _)
      (Language.IsRegular.mul (isRegular_pass _ _) (Language.IsRegular.mul (isRegular_pass _ _)
        h2)))))

theorem length_colsSyms_zero {cols : List (List Tile)} {n : ℕ} (h : ∀ c ∈ cols, c.length = n) :
    (colsSyms (σ := σ) 0 cols).length = cols.length * (n + 1) := by
  induction cols with
  | nil => simp [colsSyms]
  | cons c cols ih =>
    rw [colsSyms_cons, List.length_append, ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc)]
    simp only [colSyms, List.replicate_zero, List.nil_append, List.length_append, List.length_map,
      h c List.mem_cons_self, List.length_cons, List.length_nil]
    ring

-- The number of steps of the universal program for a transcript with `m` columns of `r + 2` tiles,
-- if every column ends within the first `N` letters of the description.
def univTime (n m r N : ℕ) : ℕ :=
  2 * n + 2 + (2 + (m * (2 * N + 2) + (m * (r + 3) + 2 + (3 * (m * (r + 3)) + 2 +
    (3 * (m * (r + 3)) + 2 + (r + 1) * (3 * (m * (r + 3)) + 2))))))

-- The universal program has an execution exactly when the word on tape `Z` followed by `true` has
-- columns that form a transcript which fits on the tapes.
theorem run_universal (hZA : Z ≠ A) (hZF : Z ≠ F) (hZS : Z ≠ S) (hAF : A ≠ F) (hAS : A ≠ S)
    (hFS : F ≠ S) {x : List Bool} (hZ : s Z = tp [] (bits x)) (hA : s A = tp [] [])
    (hF : s F = tp [] []) (hS : s S = tp [] []) :
    (Run (universal Z A F S) s t → ∃ cs c r, (∀ d ∈ cs, ∃ n, HasCol (x ++ [true]) false d n) ∧
      (∃ n, HasCol (x ++ [true]) true c n) ∧ (∀ d ∈ cs ++ [c], d.length = r + 2) ∧
        FitsAll r (cs ++ [c]) (x ++ [true])) ∧
    ∀ cs c r N, (∀ d ∈ cs, ∃ n ≤ N, HasCol (x ++ [true]) false d n) →
      (∃ n ≤ N, HasCol (x ++ [true]) true c n) → (∀ d ∈ cs ++ [c], d.length = r + 2) →
        FitsAll r (cs ++ [c]) (x ++ [true]) →
          ∃ t, RunIn (universal Z A F S) (univTime x.length (cs.length + 1) r N) s t := by
  -- the states on the way
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = Function.update s Z (tp [] (bits (x ++ [true]))) := ⟨_, rfl⟩
  have h1 := det_appendOne hZ
  rw [← hs₁] at h1
  have hF₁ : s₁ F = tp [] [] := by rw [hs₁, Function.update_of_ne hZF.symm, hF]
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = Function.update s₁ F (obT flagTape) := ⟨_, rfl⟩
  have h2 := det_setFlag hF₁
  rw [← hs₂] at h2
  have hZ₂ : s₂ Z = tp [] (bits (x ++ [true])) := by
    rw [hs₂, Function.update_of_ne hZF, hs₁, Function.update_self]
  have hA₂ : s₂ A = tp [] [] := by
    rw [hs₂, Function.update_of_ne hAF, hs₁, Function.update_of_ne hZA.symm, hA]
  have hF₂ : s₂ F = obT flagTape := by rw [hs₂, Function.update_self]
  have hS₂ : s₂ S = obT fun _ ↦ none := by
    rw [hs₂, Function.update_of_ne hFS.symm, hs₁, Function.update_of_ne hZS.symm, hS, tp_nil]
    rfl
  have hback : ∀ cols, _ := fun cols : List (List Tile) ↦
    det_goBack (i := A) (s := Function.update s₂ A (tp ((colsSyms 0 cols).reverse ++ []) []))
      (a := colsSyms 0 cols) (r := []) (by rw [Function.update_self, List.append_nil])
      (colsSyms_ne_blank 0 cols)
  simp only [Function.update_idem, List.append_nil] at hback
  have hpass : ∀ (i : ι) (T : ℤ → Option Bool) (hi : A ≠ i) (hT : s₂ i = obT T) (j : ℕ)
      (cols : List (List Tile)), _ := fun i T hi hT j cols ↦
    run_pass (s := Function.update s₂ A (tp [] (colsSyms j cols))) (T := T) hi
      (Function.update_self _ _ _) (by rw [Function.update_of_ne hi.symm, hT])
  simp only [Function.update_idem] at hpass
  have hpZ := hpass Z _ hZA.symm (hZ₂.trans (tp_bits _)) 0
  have hpF := hpass F _ hAF hF₂ 1
  have hpS := fun cols t ↦ run_passes (t := t) (j := 2) (cols := cols)
    (s := Function.update s₂ A (tp [] (colsSyms 2 cols))) hAS
    (by rw [Function.update_of_ne hAS.symm, hS₂]) (Function.update_self _ _ _)
  constructor
  · intro h
    obtain ⟨u, h3, h⟩ := run_mul.mp h
    obtain rfl := h1.1 u h3
    obtain ⟨u, h3, h⟩ := run_mul.mp h
    obtain rfl := h2.1 u h3
    obtain ⟨u, h3, h⟩ := run_mul.mp h
    obtain ⟨cs, c, hcs, hc, rfl⟩ := (run_guess hZA hZ₂ hA₂).1 h3
    obtain ⟨u, h3, h⟩ := run_mul.mp h
    rw [List.append_nil] at h3
    obtain rfl := (hback _).1 u h3
    obtain ⟨u, h3, h⟩ := run_mul.mp h
    obtain ⟨hz1, hz2, rfl⟩ := (hpZ _).1 u h3
    obtain ⟨u, h3, h⟩ := run_mul.mp h
    obtain ⟨hf1, hf2, rfl⟩ := (hpF _).1 u h3
    obtain ⟨r, hr1, hr2⟩ := (hpS _ t).1 h
    refine ⟨cs, c, r, hcs, hc, fun d hd ↦ ?_, hz2, ?_, fun j hj ↦ ?_⟩
    · have h4 := hr1 d.tail.tail (List.mem_map_of_mem (List.mem_map_of_mem hd))
      have h5 := List.length_pos_iff.mpr (hf1 d.tail (List.mem_map_of_mem hd))
      simp only [List.length_tail] at h4 h5
      omega
    · rw [rowOf_succ]
      exact hf2
    · rw [rowOf_succ, rowOf_succ]
      exact hr2 j hj
  · intro cs c r N hcs hc hlen hfit
    obtain ⟨hr0, hr1, hr2⟩ := hfit
    have hW : (colsSyms (σ := σ) 0 (cs ++ [c])).length = (cs.length + 1) * (r + 3) := by
      rw [length_colsSyms_zero hlen, List.length_append, List.length_singleton]
    have hne : ∀ d ∈ cs ++ [c], d ≠ [] := fun d hd h ↦ by simpa [h] using hlen d hd
    have hne' : ∀ d ∈ (cs ++ [c]).map List.tail, d ≠ [] := by
      intro d hd h
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
      have := hlen d' hd'
      rw [← List.length_eq_zero_iff, List.length_tail] at h
      omega
    have hW' : (colsSyms (σ := σ) 1 ((cs ++ [c]).map List.tail)).length =
        (cs.length + 1) * (r + 3) := by rw [length_colsSyms_tail 0 hne, hW]
    have hW'' : (colsSyms (σ := σ) 2 (((cs ++ [c]).map List.tail).map List.tail)).length =
        (cs.length + 1) * (r + 3) := by rw [length_colsSyms_tail 1 hne', hW']
    rw [rowOf_succ] at hr1
    have h3 := (run_guess (t := s₂) hZA hZ₂ hA₂).2 cs c N hcs hc
    have h4 := (hback (cs ++ [c])).2
    rw [← List.append_nil (List.reverse _)] at h4
    have h5 := (hpZ (cs ++ [c])).2 hne hr0
    have h6 := (hpF ((cs ++ [c]).map List.tail)).2 hne' hr1
    obtain ⟨t, h7⟩ := (hpS (((cs ++ [c]).map List.tail).map List.tail) s₂).2 r (by
      intro d hd
      obtain ⟨d₁, hd₁, rfl⟩ := List.mem_map.mp hd
      obtain ⟨d₂, hd₂, rfl⟩ := List.mem_map.mp hd₁
      rw [List.length_tail, List.length_tail, hlen d₂ hd₂]
      rfl) fun k hk ↦ by
        have := hr2 k hk
        rwa [rowOf_succ, rowOf_succ] at this
    refine ⟨t, (h1.2.mul (h2.2.mul (h3.mul (h4.mul (h5.mul (h6.mul h7)))))).mono ?_⟩
    rw [hW, hW', hW'', univTime]

/-! ### The universal program on descriptions of machines -/

-- A machine that accepts within a time bound has an accepting run within this time bound.
theorem exists_short_run {k : ℕ} {State : Type} {M : MultiTapeNTM k Bool State} {t : ℕ → ℕ}
    {L : Set (List Bool)} (hM : NTMDecidesInTime M t L) {x : List Bool} (hx : x ∈ L) :
    ∃ p : M.ComputationPath x, p.last.Halted ∧ p.last.output = [true] ∧ p.time ≤ t x.length := by
  obtain ⟨p, hp, ho⟩ := (hM.2 x).mp hx
  rcases le_total p.time (t x.length) with h | h
  · exact ⟨p, hp, ho, h⟩
  · obtain ⟨p, hhead⟩ := p
    let i : Fin (p.length + 1) := ⟨t x.length, Nat.lt_succ_of_le h⟩
    let q : M.ComputationPath x := ⟨p.take i, by rw [RelSeries.head_take, hhead]⟩
    have hq : q.last.Halted := hM.1 x q le_rfl
    have hlast : p.last = p i := MultiTapeNTM.RunPath.last_eq_of_halted p i (by
      have : (p.take i).last = p i := RelSeries.last_take p i
      rw [← this]
      exact hq)
    have : q.last = p.last := by
      rw [hlast]
      exact RelSeries.last_take p i
    exact ⟨q, hq, this ▸ ho, le_rfl⟩

theorem univTime_le {n m r N c : ℕ} (h : m ≤ c * (n + 1)) : univTime n m r N ≤
    (2 * r + 14 + c * (2 * N + 2 + 7 * (r + 3) + 3 * (r + 1) * (r + 3))) * (n + 1) := by
  have h1 : univTime n m r N = 2 * n + 2 * r + 12 +
      m * (2 * N + 2 + 7 * (r + 3) + 3 * (r + 1) * (r + 3)) := by
    simp only [univTime]
    ring
  rw [h1]
  have h2 := Nat.mul_le_mul_right (2 * N + 2 + 7 * (r + 3) + 3 * (r + 1) * (r + 3)) h
  calc _ ≤ 2 * n + 2 * r + 12 + c * (n + 1) * (2 * N + 2 + 7 * (r + 3) + 3 * (r + 1) * (r + 3)) :=
        Nat.add_le_add_left h2 _
    _ ≤ (2 * r + 14) * (n + 1) +
        c * (n + 1) * (2 * N + 2 + 7 * (r + 3) + 3 * (r + 1) * (r + 3)) :=
        Nat.add_le_add_right (by nlinarith [Nat.zero_le (r * n)]) _
    _ = _ := by ring

-- For a nondeterministic machine that decides `L` in linear time there are a table of columns and
-- a constant `C` such that the universal program has an execution on a description of the table
-- followed by ones exactly when this word followed by one more `true` is in `L`, and then it has
-- one with at most `C * (n + 1)` steps, for words of length `n`.
public theorem exists_table {k : ℕ} {State : Type} [Finite State] (M : MultiTapeNTM k Bool State)
    {c₁ c₂ : ℕ} {L : Set (List Bool)} (hM : NTMDecidesInTime M (fun n ↦ c₁ * n + c₂) L) :
    ∃ (tbl : Table) (C : ℕ), ∀ (n m : ℕ) (σ ι : Type) [DecidableEq ι] (Z A F S : ι)
      (s : Store ι (Sym σ)), Z ≠ A → Z ≠ F → Z ≠ S → A ≠ F → A ≠ S → F ≠ S →
      s Z = tp [] (bits (describe tbl n ++ List.replicate m true)) → s A = tp [] [] →
      s F = tp [] [] → s S = tp [] [] →
      (∀ t, Run (universal Z A F S) s t → describe tbl n ++ List.replicate (m + 1) true ∈ L) ∧
      (describe tbl n ++ List.replicate (m + 1) true ∈ L → ∃ t, RunIn (universal Z A F S)
        (C * ((describe tbl n ++ List.replicate m true).length + 1)) s t) := by
  obtain ⟨K, N, F', hN, hF', hKNF⟩ := exists_tiles M
  let tbl : Table := N.map (Prod.mk false) ++ F'.map (Prod.mk true)
  have hf : ∀ c, (false, c) ∈ tbl ↔ c ∈ N := by simp [tbl]
  have ht : ∀ c, (true, c) ∈ tbl ↔ c ∈ F' := by simp [tbl]
  refine ⟨tbl, 2 * K + 14 + (c₁ + c₂) * (2 * (describe tbl 0).length + 2 + 7 * (K + 3) +
    3 * (K + 1) * (K + 3)), fun n m σ ι _ Z A F S s h1 h2 h3 h4 h5 h6 hZ hA hF hS ↦ ?_⟩
  have hx : describe tbl n ++ List.replicate m true ++ [true] =
      describe tbl n ++ List.replicate (m + 1) true := by
    rw [List.append_assoc, List.replicate_succ']
  have hU := fun t ↦ run_universal (t := t) h1 h2 h3 h4 h5 h6 hZ hA hF hS
  rw [hx] at hU
  constructor
  · intro t h
    obtain ⟨cs, c, r, h7, ⟨j, h8⟩, h9, h10⟩ := (hU t).1 h
    have hc := (ht c).mp (hasCol_describe h8)
    have hr : r = K := by
      have := (h9 c (by simp)).symm.trans (hF' c hc)
      omega
    subst hr
    refine (hM.2 _).mpr ((hKNF _).2 cs c (fun d hd ↦ ?_) hc h10)
    obtain ⟨j, hj⟩ := h7 d hd
    exact (hf d).mp (hasCol_describe hj)
  · intro h
    obtain ⟨p, hp, ho, hT⟩ := exists_short_run hM h
    obtain ⟨cs, c, h7, h8, h9, h10⟩ := (hKNF _).1 p hp ho
    obtain ⟨t, h11⟩ := (hU s).2 cs c K (describe tbl 0).length
      (fun d hd ↦ exists_hasCol ((hf d).mpr (h8 d hd)) n (m + 1))
      (exists_hasCol ((ht c).mpr h9) n (m + 1)) (fun d hd ↦ by
        rcases List.mem_append.mp hd with hd | hd
        · exact hN d (h8 d hd)
        · rw [List.mem_singleton.mp hd]
          exact hF' c h9) h10
    refine ⟨t, h11.mono (univTime_le ?_)⟩
    have h12 := h7.trans hT
    simp only [List.length_append, List.length_replicate] at h12 ⊢
    nlinarith [Nat.zero_le (c₂ * ((describe tbl n).length + m))]

end Cslib.Complexity.NondetTimeHierarchy.Internal
