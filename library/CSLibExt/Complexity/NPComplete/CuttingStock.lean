/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CuttingStockDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to CUTTING STOCK

Use PARTITION's reduction to SUBSET-SUM to obtain the list of doubled weights and the
original total `d` in binary. For `d > 0`, make one item per position, with that doubled
weight as numerator and `d` as denominator. The total load is two, so two unit bins suffice
exactly when the first bin takes a sublist of numerator sum `d`. A zero total needs no items.

To repeat the common denominator without enumerating its value, a stack machine appends a
fixed suffix from the input to every item prefix. Its time is quadratic in the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CuttingStock

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Two bins and a sublist -/

private abbrev items (d : ℕ) (w : List ℕ) : List ((ℕ × ℕ) × ℕ) := w.map fun a => ((a, d), 1)

private def load (d : ℕ) (w : List ℕ) (f : Fin (items d w).length → ℕ) : ℕ :=
  ∑ j, f j * ((items d w).get j).1.1

private theorem load_cons (d a : ℕ) (w : List ℕ) (f : Fin (items d (a :: w)).length → ℕ) :
    load d (a :: w) f = f (0 : Fin ((items d w).length + 1)) * a +
      load d w (fun j => f j.succ) := by
  exact Fin.sum_univ_succ (n := (items d w).length)
    (fun j => f j * ((items d (a :: w)).get j).1.1)

private theorem capacity (d : ℕ) (hd : 0 < d) (w : List ℕ) (f : Fin (items d w).length → ℕ) :
    (∑ j, (f j : ℚ) * size (items d w, 2) j) ≤ 1 ↔ load d w f ≤ d := by
  have den (j : Fin (items d w).length) : ((items d w).get j).1.2 = d := by
    obtain ⟨a, _, he⟩ := List.mem_map.mp (List.get_mem (items d w) j)
    rw [← he]
  simp only [size, den, ← mul_div_assoc, ← Finset.sum_div, div_le_one (by exact_mod_cast hd :
    (0 : ℚ) < d)]
  unfold load
  norm_cast

-- The counts for each position add to one, even when several weights coincide.
private theorem sublist_of_loads (d : ℕ) (w : List ℕ) (f g : Fin (items d w).length → ℕ)
    (h : ∀ j, f j + g j = 1) :
    ∃ s : List ℕ, s.Sublist w ∧ s.sum = load d w f ∧ load d w f + load d w g = w.sum := by
  induction w with
  | nil => exact ⟨[], .slnil, by simp [load, items], by simp [load, items]⟩
  | cons a w ih =>
    obtain ⟨s, hs, he, ht⟩ := ih (fun j => f j.succ) (fun j => g j.succ) (fun j => h j.succ)
    let i : Fin ((items d w).length + 1) := 0
    have h0 := h i
    rw [load_cons, load_cons, List.sum_cons]
    rcases (show f i = 0 ∧ g i = 1 ∨ f i = 1 ∧ g i = 0 by omega) with ⟨hf, hg⟩ | ⟨hf, hg⟩
    · dsimp only [i] at hf hg
      rw [hf, hg, zero_mul, one_mul]
      exact ⟨s, hs.cons a, by omega, by omega⟩
    · dsimp only [i] at hf hg
      rw [hf, hg, one_mul, zero_mul]
      exact ⟨a :: s, hs.cons_cons a, by rw [List.sum_cons]; omega, by omega⟩

private theorem loads_of_sublist (d : ℕ) {s w : List ℕ} (h : s.Sublist w) :
    ∃ f g : Fin (items d w).length → ℕ, (∀ j, f j + g j = 1) ∧
      load d w f = s.sum ∧ load d w g + s.sum = w.sum ∧
      ∀ a ∈ w, a ≤ s.sum ∨ a + s.sum ≤ w.sum := by
  induction h with
  | slnil => exact ⟨fun _ => 0, fun _ => 1, fun _ => rfl, by simp [load, items]⟩
  | cons a _ ih =>
    obtain ⟨f, g, hfg, hf, hg, hb⟩ := ih
    refine ⟨Fin.cons 0 f, Fin.cons 1 g, Fin.cases rfl (fun j => hfg j), ?_⟩
    simp only [load_cons, Fin.cons_zero, Fin.cons_succ, zero_mul, one_mul, zero_add, hf,
      List.sum_cons, true_and]
    refine ⟨by rw [add_assoc, hg], fun b h => ?_⟩
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · specialize hb b hm; omega
  | cons_cons a _ ih =>
    obtain ⟨f, g, hfg, hf, hg, hb⟩ := ih
    refine ⟨Fin.cons 1 f, Fin.cons 0 g, Fin.cases rfl (fun j => hfg j), ?_⟩
    simp only [load_cons, Fin.cons_zero, Fin.cons_succ, zero_mul, one_mul, zero_add, hf,
      List.sum_cons, true_and]
    refine ⟨by rw [add_left_comm, hg], fun b h => ?_⟩
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · specialize hb b hm; omega

private theorem two_bins (d : ℕ) (hd : 0 < d) (w : List ℕ) (hw : w.sum = d * 2) :
    WellFormed (items d w, 2) ∧ CuttingStockFeasible (items d w, 2) ↔
      ∃ s : List ℕ, s.Sublist w ∧ s.sum = d := by
  have copies (j : Fin (items d w).length) : ((items d w).get j).2 = 1 := by
    obtain ⟨a, _, he⟩ := List.mem_map.mp (List.get_mem (items d w) j)
    rw [← he]
  constructor
  · rintro ⟨-, c, hc, hj⟩
    have h0 := (capacity d hd w (c 0)).mp (hc 0)
    have h1 := (capacity d hd w (c 1)).mp (hc 1)
    obtain ⟨s, hs, he, ht⟩ := sublist_of_loads d w (c 0) (c 1) (fun j => by
      have := hj j
      change ∑ b : Fin 2, c b j = ((items d w).get j).2 at this
      rwa [Fin.sum_univ_two, copies] at this)
    exact ⟨s, hs, by omega⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨f, g, hfg, hf, hg, hb⟩ := loads_of_sublist d hs
    constructor
    · intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      specialize hb a ha
      exact ⟨hd, show a ≤ d by omega⟩
    · refine ⟨fun b => if b = 0 then f else g, ?_, fun j => ?_⟩
      · dsimp only
        rw [Fin.forall_fin_two]
        exact ⟨(capacity d hd w f).mpr (by omega), (capacity d hd w g).mpr (by omega)⟩
      · change (∑ b : Fin 2, (if b = 0 then f else g) j) = ((items d w).get j).2
        rw [Fin.sum_univ_two, copies]
        exact hfg j

/-! ### Repeating the common suffix -/

private abbrev Bits := List Bool

namespace Suffix

open Turing TM2Program FramedCNF Function

-- The suffix and the accumulated output are both stored in reverse order.
private inductive Stack | src | word | tmp | acc | out
  deriving DecidableEq

private instance instFintypeStack : Fintype Stack where
  elems := ⟨↑[Stack.src, .word, .tmp, .acc, .out], by decide⟩
  complete k := by cases k <;> decide

private inductive Label | start | loop | read | save | copy | finish | done
  deriving DecidableEq

private instance instFintypeLabel : Fintype Label where
  elems := ⟨↑[Label.start, .loop, .read, .save, .copy, .finish, .done], by decide⟩
  complete l := by cases l <;> decide

private def prog : Label → TM2.Stmt (fun _ : Stack => Bool) Label Bool
  | .start => Block.read .src .word some id .start .loop .done
  | .loop => .peek .src (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .read) (.goto fun _ => .finish)
  | .read => Block.read .src .acc some id .read .save .done
  | .save => moveB .word .tmp some id .save .copy
  | .copy => splitB .tmp .word .acc some id id .copy .loop
  | .finish => moveB .acc .out some id .finish .done
  | .done => .halt

-- Each prefix is followed by one copy of the suffix. Charge the final reversal as we go.
private theorem loop (x d : Bits) (S : Stack → Bits) (hx : S .src = x)
    (hd : S .word = d.reverse) (ht : S .tmp = []) (ho : S .out = []) :
    ∃ v T, RunLe prog (x.length * (3 * d.length + 5) + (S .acc).length + 2)
      ⟨some .loop, false, S⟩ ⟨some .done, v, T⟩ ∧
      ∀ ps : List Bits, x = ps.flatMap delimit →
        T .out = (S .acc).reverse ++ ps.flatMap (· ++ d) := by
  by_cases he : x = []
  · subst he
    have r : Run prog 1 ⟨some .loop, false, S⟩ ⟨some .finish, false, S⟩ :=
      Run.single (by simp [prog, TM2.stepAux, hx])
    obtain ⟨v, T, rf, -, hout, -⟩ := moveB_run (M := prog) (self := .finish) (next := .done)
      (a := .acc) (b := .out) (d := some) (g := id) rfl (by decide)
      (S .acc) (S .acc) [] false S (by simp) rfl rfl
    refine ⟨v, T, (r.trans rf).le (by simp; omega), ?_⟩
    rintro (_ | ⟨p, ps⟩) hp
    · simpa [ho] using hout
    · have := congrArg List.length hp
      simp [length_delimit] at this
      omega
  have r : Run prog 1 ⟨some .loop, false, S⟩ ⟨some .read, true, S⟩ := by
    apply Run.single
    cases x with
    | nil => contradiction
    | cons => simp [prog, TM2.stepAux, hx]
  cases h : undelimit x with
  | none =>
    obtain ⟨v, T, rb⟩ := Block.run_none (M := prog) (self := .read) (good := .save)
      (bad := .done) (a := .src) (b := .acc) (d := some) (g := id) rfl (by decide)
      id (fun _ => rfl) x true S (by simpa) h
    refine ⟨v, T, ((r.le le_rfl).trans rb).mono (by nlinarith), ?_⟩
    rintro (_ | ⟨p, ps⟩) hp
    · exact (he hp).elim
    · simp [hp] at h
  | some pr =>
    obtain ⟨p, y⟩ := pr
    have e := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h
    have hl : x.length = 2 * p.length + 1 + y.length := by rw [e, List.length_append,
      length_delimit]
    obtain ⟨U, rp, hu, ha, hk⟩ := Block.run_delimit (M := prog) (self := .read) (good := .save)
      (bad := .done) (a := .src) (b := .acc) (d := some) (g := id) rfl (by decide)
      id (fun _ => rfl) p y true S (by simp [hx, e])
    have hw : U .word = d.reverse := (hk .word (by decide) (by decide)).trans hd
    have htmp : U .tmp = [] := (hk .tmp (by decide) (by decide)).trans ht
    obtain ⟨V, rc, hv, ht', ha', hk'⟩ := copyB_run (M := prog) (a := .word) (b := .acc)
      (t := .tmp) (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
      (first := .save) (second := .copy) (next := .loop) rfl rfl
      (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl) d.reverse [] false U
      (by simp [hw]) rfl (by rw [htmp]; rfl)
    have hacc : V .acc = d.reverse ++ (p.reverse ++ S .acc) := by simp [ha', ha]
    obtain ⟨v, T, rt, hout⟩ := loop y d V ((hk' .src (by decide) (by decide) (by decide)).trans hu)
      (hv.trans hw) (ht'.trans htmp) ((hk' .out (by decide) (by decide) (by decide)).trans
        ((hk .out (by decide) (by decide)).trans ho))
    refine ⟨v, T, ((((r.trans rp).trans rc).le le_rfl).trans rt).mono ?_, ?_⟩
    · simp only [hacc, List.length_append, List.length_reverse, hl]
      nlinarith
    · rintro (_ | ⟨q, qs⟩) hp
      · exact (he hp).elim
      · rw [hp, List.flatMap_cons, undelimit_delimit] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp [hout qs rfl, hacc, List.append_assoc]
termination_by x.length
decreasing_by omega

private abbrev component : Host.Comp where
  K := Stack
  Γ := fun _ => Bool
  L := Label
  prog := prog
  ks := [.src, .word, .tmp, .acc, .out]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

-- The auxiliary machine halts even on bad framing. Only its value on complete frames matters.
private theorem run (x : Bits) :
    ∃ v T, RunLe prog (5 * (x.length + 1) ^ 2)
      ⟨some .start, false, update (fun _ => []) .src (x.map id)⟩ ⟨some .done, v, T⟩ ∧
      ∀ (d : Bits) (ps : List Bits), x = delimit d ++ ps.flatMap delimit →
        T .out = ps.flatMap (· ++ d) := by
  let S : Stack → Bits := update (fun _ => []) .src (x.map id)
  cases h : undelimit x with
  | none =>
    obtain ⟨v, T, rb⟩ := Block.run_none (M := prog) (self := .start) (good := .loop)
      (bad := .done) (a := .src) (b := .word) (d := some) (g := id) rfl (by decide)
      id (fun _ => rfl) x false S (by simp [S]) h
    refine ⟨v, T, rb.mono (by nlinarith), fun d ps hp => ?_⟩
    simp [hp] at h
  | some pr =>
    obtain ⟨d, y⟩ := pr
    have e := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h
    obtain ⟨U, r, hu, hw, hk⟩ := Block.run_delimit (M := prog) (self := .start) (good := .loop)
      (bad := .done) (a := .src) (b := .word) (d := some) (g := id) rfl (by decide)
      id (fun _ => rfl) d y false S (by simp [S, e])
    have ha : U .acc = [] := hk .acc (by decide) (by decide)
    obtain ⟨v, T, rt, hout⟩ := loop y d U hu (by simpa [S] using hw)
      (hk .tmp (by decide) (by decide)) (hk .out (by decide) (by decide))
    refine ⟨v, T, ((r.le le_rfl).trans rt).mono ?_, fun c ps hp => ?_⟩
    · rw [ha, e, List.length_append, length_delimit, List.length_nil]
      nlinarith
    · rw [hp, undelimit_delimit] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simpa [ha] using hout ps rfl

private theorem exists_writer :
    ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ (d : Bits) (ps : List Bits),
      F (delimit d ++ ps.flatMap delimit) = ps.flatMap (· ++ d) := by
  choose v T hr he using run
  refine ⟨fun x => T x .out, ?_, fun d ps => he _ d ps rfl⟩
  apply Host.isPolyTime_reduction (c := component) (cX := .src) (cO := .out) (gX := id)
    (start := .start) (done := .done) (Equiv.refl Bool) _
    (Polynomial.C 5 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  refine ⟨v x, T x, ?_, ?_⟩
  · simpa [component] using hr x
  · change T x .out = (T x .out).map id
    simp

end Suffix

/-! ### Encoding the two-bin instance -/

open FrameLoop (polyIte polyIsEmpty)
open KeyTheorems.PHCollapse (polyConst)

-- One layer of framing, without the terminator.
private def wrap (x : Bits) : Bits := x.flatMap fun b => [true, b]

private def itemPrefix (p : Bits) : Bits := wrap (wrap (delimit p))

private def itemSuffix (q : Bits) : Bits := delimit (delimit q ++ encodeNat 1)

private theorem item_frame (a d : ℕ) :
    itemPrefix (encodeNat a) ++ itemSuffix (encodeNat d) =
      delimit (bitEncode (((a, d), 1) : (ℕ × ℕ) × ℕ)) := by
  change _ = delimit (delimit (delimit (bitEncode a) ++ bitEncode d) ++ bitEncode (1 : ℕ))
  simp only [BinaryNatEncoding.bitEncode_nat]
  rw [FrameMap.delimit_append (delimit (encodeNat a)), List.append_assoc,
    FrameMap.delimit_append]
  rfl

-- Read the framed numerators and emit a frame for each prefix, ready for the writer.
private def prefixes : Bits → Bits :=
  blocks [] (fun b => wrap (wrap (wrap [true, b]))) (fun _ => delimit (wrap (wrap [false])))

private theorem prefixes_eq (w : List ℕ) :
    prefixes (w.flatMap fun a => delimit (encodeNat a)) =
      (w.map fun a => itemPrefix (encodeNat a)).flatMap delimit := by
  induction w with
  | nil => simp [prefixes]
  | cons a w ih =>
    unfold prefixes at ih ⊢
    rw [List.flatMap_cons, blocks_frame, ih, List.map_cons, List.flatMap_cons]
    simp only [itemPrefix, DenseSAT.Converter.delimit_eq, wrap, List.nil_append,
      List.flatMap_append, List.flatMap_assoc, List.append_assoc]

private def assemble (F : Bits → Bits) (x : Bits) : Bits :=
  let d := field true false x
  if d.isEmpty then bitEncode (([], 2) : CuttingStockInstance)
  else delimit (F (delimit (itemSuffix d) ++ prefixes (field false true x))) ++ encodeNat 2

private theorem poly_assemble {F : Bits → Bits} (hf : IsPolyTime F) : IsPolyTime (assemble F) := by
  have hd := polyField true false
  have hs : IsPolyTime fun x => itemSuffix (field true false x) :=
    (polyAppend (hd.comp polyDelimit) (polyConst (encodeNat 1))).comp polyDelimit
  have hp : IsPolyTime prefixes := polyBlocks _ _ _
  have hi := polyAppend (hs.comp polyDelimit) ((polyField false true).comp hp)
  exact polyIte (hd.comp polyIsEmpty) (polyConst _)
    (polyAppend ((hi.comp hf).comp polyDelimit) (polyConst _))

private theorem assemble_eq {F : Bits → Bits} (hf : ∀ (d : Bits) (ps : List Bits),
    F (delimit d ++ ps.flatMap delimit) = ps.flatMap (· ++ d)) (w : List ℕ) (d : ℕ) :
    assemble F (encodeSS w d) =
      bitEncode ((if d = 0 then [] else items d w, 2) : CuttingStockInstance) := by
  have hempty : (encodeNat d).isEmpty = true ↔ d = 0 := by
    rw [List.isEmpty_iff]
    constructor
    · intro h
      rw [← decode_encodeNat d, h]
      rfl
    · rintro rfl; rfl
  simp only [assemble, encodeSS, field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil, hempty]
  by_cases hz : d = 0
  · simp [hz]
  rw [ite_eq_right hz, ite_eq_right hz, prefixes_eq, hf, List.flatMap_map]
  have he : (w.flatMap fun a => itemPrefix (encodeNat a) ++ itemSuffix (encodeNat d)) =
      bitEncode (items d w) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.flatMap_cons, item_frame, ih]
      rfl
  rw [he, ← BinaryNatEncoding.bitEncode_nat]
  rfl

private def reduce (F : Bits → Bits) (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then assemble F (Partition.reduceToSubsetSum x) else []

private theorem poly_reduce {F : Bits → Bits} (hf : IsPolyTime F) : IsPolyTime (reduce F) := by
  have hv : IsPolyTime fun x => (bitDecode (α := List ℕ) x).isSome := by
    simp only [decode_list_nat, Option.isSome_map]
    exact polyUndelimitBlocksIsSome
  exact polyIte hv (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    (poly_assemble hf)) (polyConst [])

private theorem reduce_correct {F : Bits → Bits} (hf : ∀ (d : Bits) (ps : List Bits),
    F (delimit d ++ ps.flatMap delimit) = ps.flatMap (· ++ d)) (x : Bits) :
    Partition.partitionDec x = cuttingStockDec (reduce F x) := by
  classical
  unfold Partition.partitionDec reduce Partition.reduceToSubsetSum
  cases hd : bitDecode (α := List ℕ) x with
  | none => rfl
  | some w =>
    simp only [Option.isSome_some, ↓reduceIte, assemble_eq hf, cuttingStockDec,
      bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    by_cases hz : w.sum = 0
    · rw [ite_eq_left hz]
      have hyes : Partition.PartitionFeasible w := ⟨[], List.nil_sublist _, hz.symm⟩
      refine iff_of_true hyes ⟨by simp [WellFormed], fun _ _ => 0, ?_, ?_⟩
      · simp
      · exact fun j => Fin.elim0 j
    · rw [ite_eq_right hz, two_bins _ (Nat.pos_of_ne_zero hz),
        Partition.feasible_iff_doubled_sublist]
      simpa using List.sum_map_mul_right w id 2

/-- **SAT reduces to CUTTING STOCK.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR1]; Eisenbrand and Shmonin
(2006); Goemans and Rothvoss (2020). -/
public theorem satDec_polyManyOneRed_cuttingStock :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cuttingStockDec := by
  obtain ⟨F, hp, he⟩ := Suffix.exists_writer
  exact (Partition.partition_npComplete.2 _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce F, poly_reduce hp, reduce_correct he⟩

end MetaMathlibExt.Complexity.NPComplete.CuttingStock
