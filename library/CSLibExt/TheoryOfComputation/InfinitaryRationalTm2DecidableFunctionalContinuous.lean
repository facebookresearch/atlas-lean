/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Transducers.InfinitaryRational
public import CSLibExt.Computability.Decidability.Basic
import Cslib.Foundations.Data.OmegaSequence.Temporal
import CSLibExt.Computability.Decidability.ContextFree
import Mathlib.Tactic.FunProp

/-!
# Functionality and continuity of Büchi transducers

`Cslib.Automata.BuchiTransducer.tm2Decidable_functional_continuous` decides whether
a finite Büchi transducer is functional and continuous on its domain. The proof
reduces a failure of local output agreement to a pair of finite paths and cycles.
A finite graph tracks the unmatched input buffer and uses signed weights to test
whether two distinct output letters occur at the same position.

Sources: functionality of a finite Büchi transducer is decidable by F. Gire (restated as Theorem
4.3 in O. Finkel, 2012), and continuity of a functional Büchi transducer on its domain is decidable
by C. Prieur, "How to decide continuity of rational functions on infinite words", *Theoretical
Computer Science* 250(1–2) (2001), 71–82, erratum 276(1–2) (2002), 445–447 (Theorem 4.4 in Finkel,
2012); together these yield the combined decision problem on arbitrary transducer tables.
-/

public section

namespace Cslib.Automata.BuchiTransducer

open ωSequence

private theorem functional_continuous_iff_coordinate {t : BuchiTransducer ℕ ℕ} :
    (∃ h : t.Functional, Continuous (t.value h)) ↔
      ∀ x y, t.Realizes x y → ∀ i, ∃ n, ∀ u v,
        u ∈ x.cylinder n → t.Realizes u v → v i = y i := by
  constructor
  · rintro ⟨hf, hc⟩ x y hxy i
    let d : t.domain := ⟨x, y, hxy⟩
    obtain ⟨n, hn⟩ :=
      (continuousAt_subtype_iff_prefix (t.value hf) d).mp (hc.continuousAt) (i + 1)
    refine ⟨n, fun u v hu huv => ?_⟩
    let e : t.domain := ⟨u, v, huv⟩
    have he := hn e hu
    rw [cylinder_def, Set.mem_ofPred_eq] at he
    rw [(value_eq_iff hf e v).mpr huv, (value_eq_iff hf d y).mpr hxy] at he
    exact he i (Nat.lt_succ_self i)
  · intro h
    have hf : t.Functional := by
      intro x y z hxy hxz
      ext i
      obtain ⟨n, hn⟩ := h x y hxy i
      exact (hn x z (by simp [cylinder_def]) hxz).symm
    refine ⟨hf, continuous_iff_continuousAt.mpr fun d => ?_⟩
    apply (continuousAt_subtype_iff_prefix (t.value hf) d).mpr
    have hd := (value_eq_iff hf d (t.value hf d)).mp rfl
    intro k
    induction k with
    | zero => exact ⟨0, fun _ _ => by simp [cylinder_def]⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hn⟩ := h d.val (t.value hf d) hd k
      refine ⟨max m n, fun e he => ?_⟩
      simp only [cylinder_def, Set.mem_ofPred_eq] at he ⊢
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hik | rfl
      · have he' : e.val ∈ d.val.cylinder m := by
          simpa only [cylinder_def, Set.mem_ofPred_eq] using
            fun j hj => he j (hj.trans_le (le_max_left m n))
        have hout := hm e he'
        rw [cylinder_def, Set.mem_ofPred_eq] at hout
        exact hout i hik
      · apply hn e.val (t.value hf e) _ ((value_eq_iff hf e _).mp rfl)
        simpa only [cylinder_def, Set.mem_ofPred_eq] using
          fun j hj => he j (hj.trans_le (le_max_right m n))

open Filter

private abbrev Label := List ℕ × List ℕ

private abbrev Path (t : BuchiTransducer ℕ ℕ) :=
  t.toBuchi.toNA.toLTS.MTr

private def startState (t : BuchiTransducer ℕ ℕ) : t.states :=
  ⟨t.initial, by simp [BuchiTable.states]⟩

private def tape (project : Label → List ℕ) (w : List Label) : List ℕ :=
  (w.map project).flatten

private theorem tape_append (project : Label → List ℕ) (u v : List Label) :
    tape project (u ++ v) = tape project u ++ tape project v := by
  simp [tape]

private theorem tape_take_succ (project : Label → List ℕ) (r : ωSequence Label) (n : ℕ) :
    tape project (r.take (n + 1)) = tape project (r.take n) ++ project (r n) := by
  rw [take_succ', tape_append]
  simp [tape]

private theorem tape_take_mono (project : Label → List ℕ) (r : ωSequence Label) :
    Monotone fun n => (tape project (r.take n)).length := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tape_take_succ, List.length_append]
  omega

private theorem tape_extract (project : Label → List ℕ) (r : ωSequence Label)
    {n m : ℕ} (h : n ≤ m) :
    tape project (r.take n) ++ tape project (r.extract n m) = tape project (r.take m) := by
  rw [← tape_append, ← extract_eq_take, append_extract_extract (Nat.zero_le _) h, extract_eq_take]

private theorem tape_spells_prefix {r : ωSequence Label} {w : ωSequence ℕ}
    {project : Label → List ℕ} (h : (r.map project).Spells w) (n : ℕ) :
    tape project (r.take n) = w.take (tape project (r.take n)).length := by
  simpa only [tape, map_take] using h.1 n

private theorem spells_of_cofinal {r : ωSequence Label} {w : ωSequence ℕ}
    {project : Label → List ℕ}
    (h : ∀ k, ∃ m, k ≤ (tape project (r.take m)).length ∧
        tape project (r.take m) = w.take (tape project (r.take m)).length) :
    (r.map project).Spells w := by
  constructor
  · intro n
    rw [← map_take]
    change tape project (r.take n) = w.take (tape project (r.take n)).length
    obtain ⟨m, hm, he⟩ := h (tape project (r.take n)).length
    by_cases hnm : n ≤ m
    · have ht := congrArg (List.take (tape project (r.take n)).length) he
      conv_lhs at ht =>
        rw [← tape_extract project r hnm, List.take_append_of_le_length le_rfl, List.take_length]
      rwa [take_take, min_eq_right hm] at ht
    · have hmn : m ≤ n := by omega
      rw [← tape_extract project r hmn, List.length_append] at hm
      have hz : tape project (r.extract m n) = [] :=
        List.length_eq_zero_iff.mp (by omega)
      rwa [← tape_extract project r hmn, hz, List.append_nil]
  · intro k
    obtain ⟨m, hm, _⟩ := h k
    exact ⟨m, by simpa only [tape, map_take] using hm⟩

private theorem spells_prepend (u : List Label) {r : ωSequence Label} {w : ωSequence ℕ}
    {project : Label → List ℕ} (h : (r.map project).Spells w) :
    ((u ++ω r).map project).Spells (tape project u ++ω w) := by
  apply spells_of_cofinal
  intro k
  obtain ⟨m, hm⟩ := h.2 k
  refine ⟨u.length + m, ?_⟩
  rw [← append_take, tape_append, tape_spells_prefix h m, List.length_append, length_take,
    ← append_take]
  have hm' : k ≤ (tape project (r.take m)).length := by simpa only [tape, map_take] using hm
  exact ⟨by omega, rfl⟩

private def repeats {α : Type*} (v : List α) (n : ℕ) : List α :=
  (List.replicate n v).flatten

private theorem repeats_succ {α : Type*} (v : List α) (n : ℕ) :
    repeats v (n + 1) = v ++ repeats v n := by
  simp [repeats, List.replicate_succ]

private theorem tape_repeats (project : Label → List ℕ) (v : List Label) (n : ℕ) :
    tape project (repeats v n) = repeats (tape project v) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeats_succ, tape_append, ih, repeats_succ]

private theorem length_repeats {α : Type*} (v : List α) (n : ℕ) :
    (repeats v n).length = n * v.length := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [repeats_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem take_period {α : Type*} [Inhabited α] {v : List α} (h : v ≠ []) (n : ℕ) :
    (ωSequence.const v).flatten.take (n * v.length) = repeats v n := by
  have hpos (i : ℕ) : 0 < ((ωSequence.const v) i).length := by
    simpa only [get_const] using List.length_pos_of_ne_nil h
  have htake (k : ℕ) : (ωSequence.const v).take k = List.replicate k v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change v :: (ωSequence.const v).take k = List.replicate (k + 1) v
      rw [ih, List.replicate_succ]
  have hc (k : ℕ) : (ωSequence.const v).cumLen k = k * v.length := by
    induction k with
    | zero => exact (Nat.zero_mul _).symm
    | succ k ih => rw [cumLen_succ, ih, get_const, Nat.succ_mul]
  rw [← hc n, ← flatten_take hpos n, htake, repeats]

private theorem spells_period {v : List Label} {project : Label → List ℕ}
    (h : tape project v ≠ []) :
    ((ωSequence.const v).flatten.map project).Spells
      (ωSequence.const (tape project v)).flatten := by
  have hv : v ≠ [] := by
    rintro rfl
    exact h rfl
  apply spells_of_cofinal
  intro k
  refine ⟨k * v.length, ?_⟩
  rw [take_period hv, tape_repeats, length_repeats, take_period h]
  exact ⟨Nat.le_mul_of_pos_right k (List.length_pos_of_ne_nil h), rfl⟩

private theorem path_repeats {t : BuchiTransducer ℕ ℕ}
    {p : t.states} {v : List Label} (h : Path t p v p) (n : ℕ) :
    Path t p (repeats v n) p := by
  induction n with
  | zero => exact .refl
  | succ n ih => rw [repeats_succ]; exact h.comp _ ih

private def GoodRun (t : BuchiTransducer ℕ ℕ) (q : t.states) (x y : ωSequence ℕ) : Prop :=
  ∃ (labels : ωSequence Label) (ss : ωSequence t.states),
    ss 0 = q ∧ t.toBuchi.toNA.toLTS.OmegaExecution ss labels ∧
      (∃ᶠ k in atTop, ss k ∈ t.toBuchi.accept) ∧
      (labels.map Prod.fst).Spells x ∧ (labels.map Prod.snd).Spells y

private theorem realizes_iff_goodRun {t : BuchiTransducer ℕ ℕ} {x y : ωSequence ℕ} :
    t.Realizes x y ↔ GoodRun t (startState t) x y := by
  constructor
  · rintro ⟨l, ⟨ss, hr, ha⟩, hi, ho⟩
    exact ⟨l, ss, Subtype.ext hr.start, hr.trans, ha, hi, ho⟩
  · rintro ⟨l, ss, hs, hr, ha, hi, ho⟩
    exact ⟨l, ⟨ss, ⟨congrArg Subtype.val hs, hr⟩, ha⟩, hi, ho⟩

private theorem GoodRun.prepend {t : BuchiTransducer ℕ ℕ} {p q : t.states} {u : List Label}
    {x y : ωSequence ℕ} (hu : Path t p u q) (h : GoodRun t q x y) :
    GoodRun t p (tape Prod.fst u ++ω x) (tape Prod.snd u ++ω y) := by
  obtain ⟨l, ss, hs, hr, ha, hi, ho⟩ := h
  obtain ⟨ss', hr', hs', _, hd⟩ := hr.append hu hs
  refine ⟨u ++ω l, ss', hs', hr', ?_, spells_prepend u hi, spells_prepend u ho⟩
  rw [← drop_frequently_iff_frequently u.length, hd]
  exact ha

private theorem GoodRun.period {t : BuchiTransducer ℕ ℕ} {p : t.states} {v : List Label}
    (ha : p ∈ t.toBuchi.accept) (hv : Path t p v p)
    (hi : tape Prod.fst v ≠ []) (ho : tape Prod.snd v ≠ []) :
    GoodRun t p (ωSequence.const (tape Prod.fst v)).flatten
      (ωSequence.const (tape Prod.snd v)).flatten := by
  have hpos (i : ℕ) : 0 < ((ωSequence.const v) i).length := by
    rw [get_const]
    apply List.length_pos_of_ne_nil
    rintro rfl
    exact hi rfl
  obtain ⟨ss, hr, hs⟩ := LTS.OmegaExecution.flatten_mTr (lts := t.toBuchi.toNA.toLTS)
    (ts := ωSequence.const p) (μls := ωSequence.const v) (fun k => by simpa using hv) hpos
  refine ⟨(ωSequence.const v).flatten, ss, by simpa using hs 0, hr, ?_,
    spells_period hi, spells_period ho⟩
  rw [frequently_iff_strictMono]
  exact ⟨_, cumLen_strictMono hpos, fun k => by simpa [hs k] using ha⟩

private def Bad (t : BuchiTransducer ℕ ℕ) : Prop :=
  ∃ (x y : ωSequence ℕ) (i : ℕ), t.Realizes x y ∧
    ∀ n, ∃ u v, u ∈ x.cylinder n ∧ t.Realizes u v ∧ v i ≠ y i

private theorem not_bad_iff {t : BuchiTransducer ℕ ℕ} :
    ¬ Bad t ↔ ∃ h : t.Functional, Continuous (t.value h) := by
  classical
  rw [functional_continuous_iff_coordinate]
  simp only [Bad]
  push Not
  exact ⟨fun h x y hxy i => h x y i hxy, fun h x y i hxy => h x y hxy i⟩

private def buffers (t : BuchiTransducer ℕ ℕ) : List (List ℕ) :=
  [] :: t.edges.flatMap (fun e =>
    (List.range (e.2.1.1.length + 1)).map fun i => e.2.1.1.drop i)

private def Live (t : BuchiTransducer ℕ ℕ) (q : t.states) : Prop :=
  ∃ p ∈ t.toBuchi.accept, ∃ u v, Path t q u p ∧ Path t p v p ∧
    tape Prod.fst v ≠ [] ∧ tape Prod.snd v ≠ []

private theorem Live.goodRun {t : BuchiTransducer ℕ ℕ} {q : t.states}
    (h : Live t q) : ∃ x y, GoodRun t q x y := by
  obtain ⟨p, hp, u, v, hu, hv, hi, ho⟩ := h
  exact ⟨_, _, (GoodRun.period hp hv hi ho).prepend hu⟩

private structure PairLasso (t : BuchiTransducer ℕ ℕ) where
  p : t.states
  q : t.states
  r : t.states
  stem : List Label
  loop : List Label
  otherStem : List Label
  otherLoop : List Label
  exit : List Label
  buffer : List ℕ
  stemPath : Path t (startState t) stem p
  loopPath : Path t p loop p
  otherStemPath : Path t (startState t) otherStem q
  otherLoopPath : Path t q otherLoop q
  exitPath : Path t q exit r
  accepting : p ∈ t.toBuchi.accept
  inputProgress : tape Prod.fst loop ≠ []
  outputProgress : tape Prod.snd loop ≠ []
  stemMatch : tape Prod.fst otherStem = tape Prod.fst stem ++ buffer
  loopMatch : buffer ++ tape Prod.fst otherLoop = tape Prod.fst loop ++ buffer
  live : Live t r
  mismatch : ∃ i a b, a ≠ b ∧ (tape Prod.snd stem)[i]? = some a ∧
    (tape Prod.snd (otherStem ++ exit))[i]? = some b ∧
      (i < (tape Prod.snd otherStem).length ∨ tape Prod.snd otherLoop = [])

private theorem take_period_prepend {u v : List ℕ} (hv : v ≠ []) (n : ℕ) :
    (u ++ω (ωSequence.const v).flatten).take (u.length + n * v.length) = u ++ repeats v n := by
  rw [← append_take, take_period hv]

private theorem coordinate_prepend {u : List ℕ} {w : ωSequence ℕ} {i a : ℕ}
    (h : u[i]? = some a) : (u ++ω w) i = a := by
  have hi : i < u.length := by
    by_contra! hn
    simp [List.getElem?_eq_none hn] at h
  rw [get_append_left _ _ _ hi]
  simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using h

private theorem PairLasso.bad {t : BuchiTransducer ℕ ℕ} (w : PairLasso t) : Bad t := by
  obtain ⟨i, a, b, hab, hai, hbi, hstage⟩ := w.mismatch
  obtain ⟨x', y', htail⟩ := w.live.goodRun
  let x := tape Prod.fst w.stem ++ω (ωSequence.const (tape Prod.fst w.loop)).flatten
  let y := tape Prod.snd w.stem ++ω (ωSequence.const (tape Prod.snd w.loop)).flatten
  have hy : y i = a := coordinate_prepend hai
  refine ⟨x, y, i, realizes_iff_goodRun.mpr
    ((GoodRun.period w.accepting w.loopPath w.inputProgress w.outputProgress).prepend
      w.stemPath), fun n => ?_⟩
  let u := w.otherStem ++ repeats w.otherLoop n ++ w.exit
  have hu : Path t (startState t) u w.r :=
    (w.otherStemPath.comp _ (path_repeats w.otherLoopPath n)).comp _ w.exitPath
  refine ⟨tape Prod.fst u ++ω x', tape Prod.snd u ++ω y', ?_,
    realizes_iff_goodRun.mpr (htail.prepend hu), ?_⟩
  · have hbuf (m : ℕ) :
        w.buffer ++ repeats (tape Prod.fst w.otherLoop) m =
          repeats (tape Prod.fst w.loop) m ++ w.buffer := by
      induction m with
      | zero => simp [repeats]
      | succ m ih =>
        rw [repeats_succ, repeats_succ, ← List.append_assoc, w.loopMatch,
          List.append_assoc, ih, ← List.append_assoc]
    have he : tape Prod.fst u =
        (tape Prod.fst w.stem ++ repeats (tape Prod.fst w.loop) n) ++
          (w.buffer ++ tape Prod.fst w.exit) := by
      simp only [u, tape_append, tape_repeats, w.stemMatch]
      rw [List.append_assoc (tape Prod.fst w.stem) w.buffer, hbuf]
      simp only [List.append_assoc]
    have hp := take_period_prepend (u := tape Prod.fst w.stem) w.inputProgress n
    rw [← hp] at he
    have hn : n ≤ (tape Prod.fst w.stem).length + n * (tape Prod.fst w.loop).length :=
      (Nat.le_mul_of_pos_right n (List.length_pos_of_ne_nil w.inputProgress)).trans
        (Nat.le_add_left _ _)
    rw [cylinder_def, Set.mem_ofPred_eq]
    intro j hj
    rw [he, append_append_ωSequence, get_append_left _ _ _ (by simpa using hj.trans_le hn),
      take_get]
  · apply ne_of_eq_of_ne (coordinate_prepend (u := tape Prod.snd u) (w := y') ?_)
      (hy.symm ▸ hab.symm)
    rcases hstage with hbefore | hsilent
    · have hb' : (tape Prod.snd w.otherStem)[i]? = some b := by
        rwa [tape_append, List.getElem?_append_left hbefore] at hbi
      simp only [u, tape_append, List.append_assoc, List.getElem?_append_left hbefore, hb']
    · have hz : repeats (tape Prod.snd w.otherLoop) n = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [length_repeats, hsilent, List.length_nil, Nat.mul_zero]
      simpa only [u, tape_append, tape_repeats, hz, List.append_nil] using hbi

private theorem take_eq_of_cylinder {x y : ωSequence ℕ} {n : ℕ}
    (h : y ∈ x.cylinder n) : y.take n = x.take n := by
  rw [cylinder_def, Set.mem_ofPred_eq] at h
  apply List.ext_getElem (by simp)
  intro i hi _
  simpa only [take_get] using h i (by simpa only [length_take] using hi)

private theorem take_tape_at_least {r : ωSequence Label} {x : ωSequence ℕ}
    (h : (r.map Prod.fst).Spells x) (k : ℕ) :
    ∃ n, k ≤ (tape Prod.fst (r.take n)).length := by
  simpa only [tape, map_take] using h.2 k

private theorem residual_mem {t : BuchiTransducer ℕ ℕ} {r : ωSequence Label}
    {ss : ωSequence t.states} (hr : t.toBuchi.toNA.toLTS.OmegaExecution ss r)
    {k : ℕ} (h : ∃ n, k ≤ (tape Prod.fst (r.take n)).length) :
    (tape Prod.fst (r.take (Nat.find h))).drop k ∈ buffers t := by
  classical
  cases he : Nat.find h with
  | zero => simp [tape, buffers]
  | succ m =>
    have hmin := Nat.find_min h (m := m) (by omega)
    have edge : ((ss m).val, r m, (ss (m + 1)).val) ∈ t.edges := hr m
    have hmax : k ≤ (tape Prod.fst (r.take (Nat.find h))).length := Nat.find_spec h
    rw [he, tape_take_succ, List.length_append] at hmax
    have hl : (tape Prod.fst (r.take m)).length ≤ k := by omega
    rw [tape_take_succ, List.drop_append, List.drop_eq_nil_of_le hl, List.nil_append]
    simp only [buffers, List.mem_cons, List.mem_flatMap]
    right
    refine ⟨_, edge, List.mem_map.mpr ⟨k - (tape Prod.fst (r.take m)).length, ?_, rfl⟩⟩
    apply List.mem_range.mpr
    change k - (tape Prod.fst (r.take m)).length < (r m).1.length + 1
    omega

private theorem take_tape_match {s r : ωSequence Label} {x u : ωSequence ℕ}
    (hs : (s.map Prod.fst).Spells x) (hr : (r.map Prod.fst).Spells u)
    {n m k : ℕ} (hn : (tape Prod.fst (s.take n)).length ≤ k)
    (hm : (tape Prod.fst (s.take n)).length ≤ (tape Prod.fst (r.take m)).length)
    (hux : u ∈ x.cylinder k) :
    tape Prod.fst (r.take m) = tape Prod.fst (s.take n) ++
      (tape Prod.fst (r.take m)).drop (tape Prod.fst (s.take n)).length := by
  have h := congrArg (List.take (tape Prod.fst (s.take n)).length)
    (take_eq_of_cylinder hux)
  simp only [take_take, Nat.min_eq_right hn] at h
  have hpre : (tape Prod.fst (r.take m)).take (tape Prod.fst (s.take n)).length =
      tape Prod.fst (s.take n) := by
    rw [tape_spells_prefix hr, take_take, Nat.min_eq_right hm]
    rw [h]
    exact (tape_spells_prefix hs n).symm
  conv_lhs => rw [← List.take_append_drop (tape Prod.fst (s.take n)).length
    (tape Prod.fst (r.take m)), hpre]

private theorem next_cut {r : ωSequence Label} {x y : ωSequence ℕ} {acc : ℕ → Prop}
    (hi : (r.map Prod.fst).Spells x) (ho : (r.map Prod.snd).Spells y)
    (ha : ∃ᶠ n in atTop, acc n) (m k : ℕ) :
    ∃ n, m < n ∧ acc n ∧
      (tape Prod.fst (r.take m)).length < (tape Prod.fst (r.take n)).length ∧
      max k (tape Prod.snd (r.take m)).length < (tape Prod.snd (r.take n)).length := by
  obtain ⟨a, h₁⟩ := take_tape_at_least hi ((tape Prod.fst (r.take m)).length + 1)
  obtain ⟨b, h₂⟩ := ho.2 (max k (tape Prod.snd (r.take m)).length + 1)
  rw [← map_take] at h₂
  obtain ⟨n, hn, hacc⟩ := frequently_atTop.mp ha (max (m + 1) (max a b))
  refine ⟨n, by omega, hacc, ?_, ?_⟩
  · exact h₁.trans (tape_take_mono Prod.fst r (by omega))
  · exact h₂.trans (tape_take_mono Prod.snd r (by omega))

private theorem live_of_run {t : BuchiTransducer ℕ ℕ} {r : ωSequence Label}
    {ss : ωSequence t.states} {x y : ωSequence ℕ}
    (hr : t.toBuchi.toNA.toLTS.OmegaExecution ss r)
    (hi : (r.map Prod.fst).Spells x) (ho : (r.map Prod.snd).Spells y)
    (ha : ∃ᶠ n in atTop, ss n ∈ t.toBuchi.accept) (j : ℕ) : Live t (ss j) := by
  obtain ⟨p, hp, hf⟩ := frequently_in_finite_type.mp ha
  obtain ⟨m, hjm, hm⟩ := frequently_atTop.mp hf j
  obtain ⟨n, hmn, hn, hni, hno⟩ := next_cut hi ho hf m 0
  refine ⟨p, hp, r.extract j m, r.extract m n, ?_, ?_, ?_, ?_⟩
  · simpa only [hm] using hr.extract_mTr hjm
  · simpa only [hm, hn] using hr.extract_mTr hmn.le
  · intro he
    have h := tape_extract Prod.fst r hmn.le
    rw [he, List.append_nil] at h
    exact hni.ne (congrArg List.length h)
  · intro he
    have h := tape_extract Prod.snd r hmn.le
    rw [he, List.append_nil] at h
    exact (lt_of_le_of_lt (le_max_right _ _) hno).ne (congrArg List.length h)

private theorem cut_stream {t : BuchiTransducer ℕ ℕ} {r : ωSequence Label}
    {ss : ωSequence t.states} {x y : ωSequence ℕ}
    (hi : (r.map Prod.fst).Spells x) (ho : (r.map Prod.snd).Spells y)
    (ha : ∃ᶠ n in atTop, ss n ∈ t.toBuchi.accept) (k : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ n, ss (f n) ∈ t.toBuchi.accept) ∧
      StrictMono (fun n => (tape Prod.fst (r.take (f n))).length) ∧
      StrictMono (fun n => (tape Prod.snd (r.take (f n))).length) ∧
      (∀ n, k < (tape Prod.snd (r.take (f n))).length) := by
  classical
  choose next hstep using fun m => next_cut hi ho ha m k
  let f : ℕ → ℕ := fun n => next^[n + 1] 0
  have hf0 : f 0 = next 0 := rfl
  have hfs (n : ℕ) : f (n + 1) = next (f n) := Function.iterate_succ_apply' next _ _
  refine ⟨f, strictMono_nat_of_lt_succ (fun n => hfs n ▸ (hstep (f n)).1),
    ?_, strictMono_nat_of_lt_succ (fun n => ?_), strictMono_nat_of_lt_succ (fun n => ?_), ?_⟩
  · rintro (_ | n)
    · exact hf0 ▸ (hstep 0).2.1
    · exact hfs n ▸ (hstep (f n)).2.1
  · rw [hfs]
    exact (hstep _).2.2.1
  · rw [hfs]
    exact lt_of_le_of_lt (le_max_right _ _) (hstep _).2.2.2
  · rintro (_ | n)
    · rw [hf0]
      exact lt_of_le_of_lt (le_max_left _ _) (hstep _).2.2.2
    · rw [hfs]
      exact lt_of_le_of_lt (le_max_left _ _) (hstep _).2.2.2

private theorem bad_pairLasso {t : BuchiTransducer ℕ ℕ} (h : Bad t) :
    ∃ w : PairLasso t, w.buffer ∈ buffers t := by
  classical
  obtain ⟨x, y, k, hxy, hn⟩ := h
  obtain ⟨s, ss, hst, hs, hsa, hsi, hso⟩ := realizes_iff_goodRun.mp hxy
  obtain ⟨f, hf, hfa, hfi, hfo, hfk⟩ := cut_stream hsi hso hsa k
  let Cut := t.states × t.states × {b // b ∈ (buffers t).toFinset} × Fin (k + 2)
  let N := Fintype.card Cut
  let n := (tape Prod.fst (s.take (f N))).length
  obtain ⟨u, v, hu, huv, hdif⟩ := hn n
  obtain ⟨r, rs, hrt, hr, hra, hri, hro⟩ := realizes_iff_goodRun.mp huv
  let m (j : ℕ) := Nat.find (take_tape_at_least hri (tape Prod.fst (s.take j)).length)
  have hm (j : ℕ) : (tape Prod.fst (s.take j)).length ≤ (tape Prod.fst (r.take (m j))).length :=
    Nat.find_spec (take_tape_at_least hri (tape Prod.fst (s.take j)).length)
  have hmono : Monotone m := by
    intro i j hij
    exact Nat.find_min' (take_tape_at_least hri (tape Prod.fst (s.take i)).length)
      ((tape_take_mono Prod.fst s hij).trans (hm j))
  let b (j : ℕ) := (tape Prod.fst (r.take (m j))).drop (tape Prod.fst (s.take j)).length
  have hb (j : ℕ) : b j ∈ buffers t := residual_mem hr _
  let info (j : Fin (N + 1)) : Cut :=
    (ss (f j), rs (m (f j)), ⟨b (f j), List.mem_toFinset.mpr (hb (f j))⟩,
      ⟨min (k + 1) (tape Prod.snd (r.take (m (f j)))).length,
        lt_of_le_of_lt (min_le_left _ _) (Nat.lt_succ_self _)⟩)
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt info (by simp [N])
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : Fin (N + 1), i < j ∧ info i = info j := by
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact ⟨i, j, hl, heq⟩
    · exact ⟨j, i, hl, heq.symm⟩
  have h₁ : f i < f j := hf hij
  have h₂ := hmono h₁.le
  have hss : ss (f i) = ss (f j) := congrArg Prod.fst heq
  have hrs : rs (m (f i)) = rs (m (f j)) := congrArg (fun w : Cut => w.2.1) heq
  have hbuf : b (f i) = b (f j) := congrArg (fun w : Cut => w.2.2.1.val) heq
  have hcap : min (k + 1) (tape Prod.snd (r.take (m (f i)))).length =
      min (k + 1) (tape Prod.snd (r.take (m (f j)))).length :=
    congrArg (fun w : Cut => w.2.2.2.val) heq
  have hmatch (a : Fin (N + 1)) :
      tape Prod.fst (r.take (m (f a))) = tape Prod.fst (s.take (f a)) ++ b (f a) :=
    take_tape_match hsi hri (hfi.monotone (Nat.le_of_lt_succ a.isLt)) (hm (f a)) hu
  obtain ⟨e, he⟩ := hro.2 (k + 1)
  rw [← map_take] at he
  let d := max (m (f i)) e
  have hd : m (f i) ≤ d := le_max_left _ _
  have houd : k < (tape Prod.snd (r.take d)).length :=
    he.trans (tape_take_mono Prod.snd r (le_max_right _ _))
  refine ⟨{
    p := ss (f i)
    q := rs (m (f i))
    r := rs d
    stem := s.take (f i)
    loop := s.extract (f i) (f j)
    otherStem := r.take (m (f i))
    otherLoop := r.extract (m (f i)) (m (f j))
    exit := r.extract (m (f i)) d
    buffer := b (f i)
    stemPath := by simpa only [hst, extract_eq_take] using hs.extract_mTr (Nat.zero_le (f i))
    loopPath := by simpa only [← hss] using hs.extract_mTr h₁.le
    otherStemPath := by
      simpa only [hrt, extract_eq_take] using hr.extract_mTr (Nat.zero_le (m (f i)))
    otherLoopPath := by simpa only [← hrs] using hr.extract_mTr h₂
    exitPath := hr.extract_mTr hd
    accepting := hfa _
    inputProgress := ?_
    outputProgress := ?_
    stemMatch := hmatch i
    loopMatch := ?_
    live := live_of_run hr hri hro hra d
    mismatch := ?_
  }, hb _⟩
  · intro heq
    have he := tape_extract Prod.fst s h₁.le
    rw [heq, List.append_nil] at he
    exact (hfi hij).ne (congrArg List.length he)
  · intro heq
    have he := tape_extract Prod.snd s h₁.le
    rw [heq, List.append_nil] at he
    exact (hfo hij).ne (congrArg List.length he)
  · apply List.append_cancel_left (as := tape Prod.fst (s.take (f i)))
    rw [← List.append_assoc, ← hmatch i, tape_extract Prod.fst r h₂,
      ← List.append_assoc, tape_extract Prod.fst s h₁.le, hmatch j, hbuf]
  · refine ⟨k, y k, v k, hdif.symm, ?_, ?_, ?_⟩
    · rw [tape_spells_prefix hso]
      exact getElem?_take (hfk _)
    · rw [tape_append, tape_extract Prod.snd r hd, tape_spells_prefix hro]
      exact getElem?_take houd
    · by_cases hk : k < (tape Prod.snd (r.take (m (f i)))).length
      · exact Or.inl hk
      · right
        have hend := tape_extract Prod.snd r h₂
        rw [← hend, List.length_append] at hcap
        have : (tape Prod.snd (r.extract (m (f i)) (m (f j)))).length = 0 := by
          by_cases he : (tape Prod.snd (r.take (m (f i)))).length + 1 +
              (tape Prod.snd (r.extract (m (f i)) (m (f j)))).length ≤ k + 1 <;> omega
        exact List.length_eq_zero_iff.mp this

private def BoundedBuffer (t : BuchiTransducer ℕ ℕ) (b : List ℕ) : Prop :=
  b = [] ∨ ∃ e ∈ t.edges, b <:+: e.2.1.1

private theorem boundedBuffer_infix {t : BuchiTransducer ℕ ℕ} {a b : List ℕ}
    (h : a <:+: b) (hb : BoundedBuffer t b) : BoundedBuffer t a := by
  rcases hb with rfl | ⟨e, he, hi⟩
  · exact Or.inl (List.length_eq_zero_iff.mp (by simpa using h.length_le))
  · exact Or.inr ⟨e, he, h.trans hi⟩

private abbrev Residual := List ℕ × List ℕ

private def ValidResidual (t : BuchiTransducer ℕ ℕ) (a : Residual) : Prop :=
  BoundedBuffer t a.1 ∧ BoundedBuffer t a.2 ∧ (a.1 = [] ∨ a.2 = [])

private def Aligned (a b : Residual) (u v : List ℕ) : Prop :=
  a.1 ++ u ++ b.2 = a.2 ++ v ++ b.1

private theorem align_empty {a b : Residual} (ha : a.1 = [] ∨ a.2 = [])
    (hb : b.1 = [] ∨ b.2 = []) (h : Aligned a b [] []) : a = b := by
  rcases a with ⟨p, q⟩
  rcases b with ⟨r, s⟩
  change p ++ [] ++ s = q ++ [] ++ r at h
  simp only [List.append_nil] at h
  rcases ha with hp | hq <;> rcases hb with hr | hs <;>
    simp_all [Prod.mk.injEq]

private theorem align_left {a b c : Residual} {x u v : List ℕ}
    (h : Aligned a b x []) (h' : Aligned b c u v) (hb : b.1 = [] ∨ b.2 = []) :
    Aligned a c (x ++ u) v := by
  simp only [Aligned, List.append_nil] at h h' ⊢
  rcases hb with hn | hn
  · simp only [hn, List.nil_append, List.append_nil] at h h'
    calc
      a.1 ++ (x ++ u) ++ c.2 = (a.1 ++ x) ++ (u ++ c.2) := by simp [List.append_assoc]
      _ = (a.1 ++ x) ++ (b.2 ++ v ++ c.1) := by rw [h']
      _ = (a.1 ++ x ++ b.2) ++ v ++ c.1 := by simp [List.append_assoc]
      _ = _ := by rw [h]
  · simp only [hn, List.nil_append, List.append_nil] at h h'
    calc
      a.1 ++ (x ++ u) ++ c.2 = (a.1 ++ x) ++ (u ++ c.2) := by simp [List.append_assoc]
      _ = a.2 ++ (b.1 ++ u ++ c.2) := by rw [h]; simp [List.append_assoc]
      _ = _ := by rw [h', List.append_assoc]

private theorem aligned_swap {a b : Residual} {u v : List ℕ} :
    Aligned a.swap b.swap v u ↔ Aligned a b u v :=
  eq_comm

private theorem residual_swap {t : BuchiTransducer ℕ ℕ} {a : Residual} :
    ValidResidual t a.swap ↔ ValidResidual t a := by
  simp only [ValidResidual, Prod.fst_swap, Prod.snd_swap, or_comm (b := a.1 = [])]
  tauto

private theorem align_advance {t : BuchiTransducer ℕ ℕ} {a c : Residual} {x u v : List ℕ}
    (ha : ValidResidual t a) (hc : ValidResidual t c) (hx : BoundedBuffer t x)
    (h : Aligned a c (x ++ u) v) (hmove : a.1 = [] ∨ v = []) :
    ∃ b : Residual, ValidResidual t b ∧ Aligned a b x [] ∧ Aligned b c u v := by
  simp only [Aligned] at h
  by_cases hn : a.1 = []
  · simp only [hn, List.nil_append, List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨r, h₁, h₂⟩ | ⟨r, h₁, h₂⟩
    · have hb : BoundedBuffer t r :=
        boundedBuffer_infix (by rw [h₁]; exact ⟨x, [], by simp⟩) ha.2.1
      refine ⟨([], r), ⟨Or.inl rfl, hb, Or.inl rfl⟩, ?_, ?_⟩
      · simpa [Aligned, hn] using h₁.symm
      · simpa [Aligned, List.append_assoc] using h₂
    · have hb : BoundedBuffer t r :=
        boundedBuffer_infix (by rw [h₁]; exact ⟨a.2, [], by simp⟩) hx
      refine ⟨(r, []), ⟨hb, Or.inl rfl, Or.inr rfl⟩, ?_, ?_⟩
      · simpa [Aligned, hn] using h₁
      · simpa [Aligned, List.append_assoc] using h₂.symm
  · have hv := hmove.resolve_left hn
    have hz' := ha.2.2.resolve_left hn
    simp only [hv, hz', List.append_nil, List.nil_append, ← List.append_assoc] at h
    refine ⟨(a.1 ++ x, []), ⟨boundedBuffer_infix ⟨[], u ++ c.2, by
      simpa [List.append_assoc] using h⟩ hc.1, Or.inl rfl, Or.inr rfl⟩,
      by simp [Aligned, hz'], by simpa [Aligned, hv, List.append_assoc] using h⟩

private abbrev SyncState (t : BuchiTransducer ℕ ℕ) := t.states × t.states × Residual

private abbrev Move := Bool × Label

private def syncLTS (t : BuchiTransducer ℕ ℕ) : LTS (SyncState t) Move where
  Tr a e b := ValidResidual t b.2.2 ∧
    if e.1 then
      t.toBuchi.Tr a.1 e.2 b.1 ∧ a.2.1 = b.2.1 ∧ Aligned a.2.2 b.2.2 e.2.1 []
    else
      a.1 = b.1 ∧ t.toBuchi.Tr a.2.1 e.2 b.2.1 ∧ Aligned a.2.2 b.2.2 [] e.2.1

private def leftTrace (w : List Move) : List Label :=
  w.filterMap (fun e => bif e.1 then some e.2 else none)

private def rightTrace (w : List Move) : List Label :=
  w.filterMap (fun e => bif e.1 then none else some e.2)

private theorem sync_sound {t : BuchiTransducer ℕ ℕ} {a b : SyncState t}
    {w : List Move} (h : (syncLTS t).MTr a w b) (ha : ValidResidual t a.2.2) :
    Path t a.1 (leftTrace w) b.1 ∧ Path t a.2.1 (rightTrace w) b.2.1 ∧
      Aligned a.2.2 b.2.2 (tape Prod.fst (leftTrace w)) (tape Prod.fst (rightTrace w)) := by
  induction h with
  | refl =>
    refine ⟨.refl, .refl, ?_⟩
    rcases ha.2.2 with h | h <;> simp [Aligned, leftTrace, rightTrace, tape, h]
  | @stepL a e c w b he _ ih =>
    rcases e with ⟨d, l⟩
    cases d with
    | false =>
      obtain ⟨hc, hp, ht, hsync⟩ := he
      obtain ⟨hl, hr, hw⟩ := ih hc
      exact ⟨hp ▸ hl, .stepL ht hr,
        aligned_swap.mp (align_left (aligned_swap.mpr hsync) (aligned_swap.mpr hw)
          ((residual_swap.mpr hc).2.2))⟩
    | true =>
      obtain ⟨hc, ht, hq, hsync⟩ := he
      obtain ⟨hl, hr, hw⟩ := ih hc
      exact ⟨.stepL ht hl, hq ▸ hr, align_left hsync hw hc.2.2⟩

private theorem sync_complete {t : BuchiTransducer ℕ ℕ} {a b : SyncState t}
    {u v : List Label} (hu : Path t a.1 u b.1) (hv : Path t a.2.1 v b.2.1)
    (ha : ValidResidual t a.2.2) (hb : ValidResidual t b.2.2)
    (h : Aligned a.2.2 b.2.2 (tape Prod.fst u) (tape Prod.fst v)) :
    ∃ w, (syncLTS t).MTr a w b ∧ leftTrace w = u ∧ rightTrace w = v := by
  have leftMove {p : t.states} {l : Label} {z : List Label}
      (he : t.toBuchi.Tr a.1 l p) (hp : Path t p z b.1) (hu : u = l :: z)
      (hm : a.2.2.1 = [] ∨ v = []) :
      ∃ w, (syncLTS t).MTr a w b ∧ leftTrace w = u ∧ rightTrace w = v := by
    have h' : Aligned a.2.2 b.2.2 (l.1 ++ tape Prod.fst z) (tape Prod.fst v) := by
      simpa only [hu, tape, List.map_cons, List.flatten_cons] using h
    have he' : (a.1.val, l, p.val) ∈ t.edges := he
    obtain ⟨c, hc, hstep, hrest⟩ := align_advance ha hb (Or.inr ⟨_, he', ⟨[], [], by simp⟩⟩)
      h' (hm.imp_right fun hv => by simp [hv, tape])
    let mid : SyncState t := (p, a.2.1, c)
    have hlt : z.length + v.length < u.length + v.length := by simp [hu]
    obtain ⟨w, hw, hwl, hwr⟩ := sync_complete (a := mid) hp hv hc hb hrest
    refine ⟨(true, l) :: w, ?_, ?_, hwr⟩
    · exact LTS.MTr.stepL (s2 := mid) ⟨hc, he, rfl, hstep⟩ hw
    · change l :: leftTrace w = u
      rw [hwl, hu]
  have rightMove {q : t.states} {r : Label} {z : List Label}
      (he : t.toBuchi.Tr a.2.1 r q) (hq : Path t q z b.2.1) (hv : v = r :: z)
      (hm : a.2.2.2 = [] ∨ u = []) :
      ∃ w, (syncLTS t).MTr a w b ∧ leftTrace w = u ∧ rightTrace w = v := by
    have h' : Aligned a.2.2.swap b.2.2.swap (r.1 ++ tape Prod.fst z) (tape Prod.fst u) := by
      simpa only [hv, tape, List.map_cons, List.flatten_cons] using aligned_swap.mpr h
    have he' : (a.2.1.val, r, q.val) ∈ t.edges := he
    obtain ⟨c, hc, hstep, hrest⟩ := align_advance (residual_swap.mpr ha) (residual_swap.mpr hb)
      (Or.inr ⟨_, he', ⟨[], [], by simp⟩⟩) h' (hm.imp_right fun hu => by simp [hu, tape])
    let mid : SyncState t := (a.1, q, c.swap)
    have hlt : u.length + z.length < u.length + v.length := by simp [hv]
    obtain ⟨w, hw, hwl, hwr⟩ := sync_complete (a := mid) hu hq (residual_swap.mpr hc) hb
      (aligned_swap.mp hrest)
    refine ⟨(false, r) :: w, ?_, hwl, ?_⟩
    · exact LTS.MTr.stepL (s2 := mid) ⟨residual_swap.mpr hc, rfl, he, aligned_swap.mp hstep⟩ hw
    · change r :: rightTrace w = v
      rw [hwr, hv]
  cases u with
  | nil =>
    cases v with
    | nil =>
      have he := align_empty ha.2.2 hb.2.2 h
      have hab : a = b := Prod.ext (hu.nil_eq _) (Prod.ext (hv.nil_eq _) he)
      subst b
      exact ⟨[], .refl, rfl, rfl⟩
    | cons r z =>
      obtain ⟨_, he, hq⟩ := LTS.MTr.cons_iff.mp hv
      exact rightMove he hq rfl (Or.inr rfl)
  | cons l z =>
    obtain ⟨_, he, hp⟩ := LTS.MTr.cons_iff.mp hu
    cases v with
    | nil => exact leftMove he hp rfl (Or.inr rfl)
    | cons r w =>
      rcases ha.2.2 with hl | hr
      · exact leftMove he hp rfl (Or.inl hl)
      · obtain ⟨_, he', hq⟩ := LTS.MTr.cons_iff.mp hv
        exact rightMove he' hq rfl (Or.inl hr)
termination_by u.length + v.length
decreasing_by all_goals exact hlt

private inductive WeightedPath {V : Type*} (edge : V → ℤ → V → Prop) : V → ℤ → V → Prop
  | nil (p) : WeightedPath edge p 0 p
  | tail {p q r : V} {n w : ℤ} :
      WeightedPath edge p n q → edge q w r → WeightedPath edge p (n + w) r

private theorem WeightedPath.single {V : Type*} {edge : V → ℤ → V → Prop}
    {p q : V} {w : ℤ} (h : edge p w q) : WeightedPath edge p w q := by
  simpa only [zero_add] using (WeightedPath.nil p).tail h

private theorem WeightedPath.comp {V : Type*} {edge : V → ℤ → V → Prop}
    {p q r : V} {n m : ℤ} (h : WeightedPath edge p n q) (h' : WeightedPath edge q m r) :
    WeightedPath edge p (n + m) r := by
  induction h' with
  | nil => simpa only [add_zero] using h
  | tail _ he ih => simpa only [add_assoc] using ih.tail he

private inductive Balanced {V : Type*} (edge : V → ℤ → V → Prop) : V → V → Prop
  | nil (p) : Balanced edge p p
  | zero {p q : V} : edge p 0 q → Balanced edge p q
  | comp {p q r : V} : Balanced edge p q → Balanced edge q r → Balanced edge p r
  | nest {s : ℤ} {p q r u : V} :
      (s = 1 ∨ s = -1) → edge p s q → Balanced edge q r → edge r (-s) u → Balanced edge p u

private theorem Balanced.path {V : Type*} {edge : V → ℤ → V → Prop} {p q : V}
    (h : Balanced edge p q) : WeightedPath edge p 0 q := by
  induction h with
  | nil => exact .nil _
  | zero h => exact .single h
  | comp _ _ ih ih' => simpa only [add_zero] using ih.comp ih'
  | nest _ he _ he' ih =>
    simpa only [add_zero, add_neg_cancel] using ((WeightedPath.single he).comp ih).tail he'

private inductive Unmatched {V : Type*} (edge : V → ℤ → V → Prop) (s : ℤ) :
    ℕ → V → V → Prop
  | zero {p q : V} : Balanced edge p q → Unmatched edge s 0 p q
  | succ {n : ℕ} {p q r u : V} : Unmatched edge s n p q → edge q s r → Balanced edge r u →
      Unmatched edge s (n + 1) p u

private theorem Unmatched.extend {V : Type*} {edge : V → ℤ → V → Prop} {s : ℤ}
    {p q r : V} {n : ℕ} (h : Unmatched edge s n p q) (h' : Balanced edge q r) :
    Unmatched edge s n p r := by
  cases h with
  | zero hz => exact .zero (hz.comp h')
  | succ h he hb => exact .succ h he (hb.comp h')

private theorem unit_path_normal {V : Type*} {edge : V → ℤ → V → Prop}
    (unit : ∀ {p q w}, edge p w q → w = 0 ∨ w = 1 ∨ w = -1)
    {p q : V} {n : ℤ} (h : WeightedPath edge p n q) :
    (∃ k : ℕ, n = k ∧ Unmatched edge 1 k p q) ∨
      ∃ k : ℕ, n = -(k : ℤ) ∧ Unmatched edge (-1) k p q := by
  induction h with
  | nil => exact Or.inl ⟨0, rfl, .zero (.nil _)⟩
  | @tail q r n w _ he ih =>
    rcases unit he with rfl | rfl | rfl
    · rcases ih with ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩
      · exact Or.inl ⟨k, add_zero _, hk.extend (.zero he)⟩
      · exact Or.inr ⟨k, add_zero _, hk.extend (.zero he)⟩
    · rcases ih with ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩
      · exact Or.inl ⟨k + 1, by omega, .succ hk he (.nil _)⟩
      · cases hk with
        | zero hb => exact Or.inl ⟨1, by omega, .succ (.zero hb) he (.nil _)⟩
        | succ hk he' hb =>
          exact Or.inr ⟨_, by omega, hk.extend (.nest (Or.inr rfl) he' hb he)⟩
    · rcases ih with ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩
      · cases hk with
        | zero hb => exact Or.inr ⟨1, by omega, .succ (.zero hb) he (.nil _)⟩
        | succ hk he' hb =>
          exact Or.inl ⟨_, by omega, hk.extend (.nest (Or.inl rfl) he' hb he)⟩
      · exact Or.inr ⟨k + 1, by omega, .succ hk he (.nil _)⟩

private theorem balanced_iff_path {V : Type*} {edge : V → ℤ → V → Prop}
    (unit : ∀ {p q w}, edge p w q → w = 0 ∨ w = 1 ∨ w = -1) (p q : V) :
    Balanced edge p q ↔ WeightedPath edge p 0 q := by
  refine ⟨Balanced.path, fun h => ?_⟩
  rcases unit_path_normal (edge := edge) unit h with ⟨k, hk, hu⟩ | ⟨k, hk, hu⟩
  · have hz : k = 0 := by omega
    subst k
    cases hu with | zero hb => exact hb
  · have hz : k = 0 := by omega
    subst k
    cases hu with | zero hb => exact hb

private abbrev WEdge (V : Type*) := V × ℤ × V

private def edgeRel {V : Type*} (E : List (WEdge V)) (p : V) (w : ℤ) (q : V) : Prop :=
  (p, w, q) ∈ E

private def vertices {V : Type*} (E : List (WEdge V)) (p q : V) : List V :=
  p :: q :: E.flatMap fun e => [e.1, e.2.2]

private theorem edge_vertices {V : Type*} {E : List (WEdge V)} {p wq x y : V} {z : ℤ}
    (h : edgeRel E x z y) : x ∈ vertices E p wq ∧ y ∈ vertices E p wq := by
  have hm : ∀ a ∈ ([x, y] : List V), a ∈ vertices E p wq := by
    intro a ha
    simp only [vertices, List.mem_cons, List.mem_flatMap]
    exact Or.inr (Or.inr ⟨(x, z, y), h, by simpa only [List.mem_cons] using ha⟩)
  exact ⟨hm _ (by simp), hm _ (by simp)⟩

private theorem WeightedPath.end_mem {V : Type*} {E : List (WEdge V)} {p q a b : V} {w : ℤ}
    (h : WeightedPath (edgeRel E) a w b) (ha : a ∈ vertices E p q) :
    b ∈ vertices E p q := by
  cases h with
  | nil => exact ha
  | tail _ he => exact (edge_vertices he).2

open Encodable
open Cslib.Language.EncodedCFG

private def pairCode {V : Type*} [Encodable V] (p q : V) : ℕ := encode (p, q)

private def pairRule {V : Type*} [Encodable V] (p q : V) (rhs : List ℕ) :
    ℕ × List (ℕ ⊕ Unit) :=
  (pairCode p q, rhs.map Sum.inl)

private theorem pairCode_inj {V : Type*} [Encodable V] {p q a b : V}
    (h : pairCode p q = pairCode a b) : p = a ∧ q = b :=
  Prod.mk.inj (encode_injective h)

private def opposite (a b : ℤ) : Bool :=
  (a == 1 && b == -1) || (a == -1 && b == 1)

private def balanceRules {V : Type*} [Encodable V] (E : List (WEdge V)) (v : List V) :
    List (ℕ × List (ℕ ⊕ Unit)) :=
  (v.map fun p => pairRule p p []) ++
    ((E.filter fun e => e.2.1 == 0).map fun e => pairRule e.1 e.2.2 []) ++
    (v.flatMap fun p => v.flatMap fun q => v.map fun r =>
      pairRule p r [pairCode p q, pairCode q r]) ++
    (E.flatMap fun e => (E.filter fun f => opposite e.2.1 f.2.1).map fun f =>
      pairRule e.1 f.2.2 [pairCode e.2.2 f.1])

private theorem balanceRules_rhs {V : Type*} [Encodable V] {E : List (WEdge V)} {v : List V}
    {r : ℕ × List (ℕ ⊕ Unit)} (hr : r ∈ balanceRules E v)
    (h : ∀ a, Sum.inl a ∈ r.2 →
      ∃ p q, a = pairCode p q ∧ Balanced (edgeRel E) p q) :
    ∃ p q, r.1 = pairCode p q ∧ Balanced (edgeRel E) p q := by
  simp only [balanceRules, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    beq_iff_eq] at hr
  rcases hr with ((⟨p, _, rfl⟩ | ⟨⟨p, z, q⟩, he, rfl⟩) | ⟨p, _, q, _, r, _, rfl⟩) |
    ⟨⟨p, z, q⟩, he, ⟨r, w, s⟩, ⟨hf, hop⟩, rfl⟩
  · exact ⟨_, _, rfl, .nil _⟩
  · obtain ⟨he', rfl⟩ := he
    exact ⟨_, _, rfl, .zero he'⟩
  · obtain ⟨a, b, hab, hh⟩ := h (pairCode p q) (by simp [pairRule])
    obtain ⟨c, d, hcd, hh'⟩ := h (pairCode q r) (by simp [pairRule])
    obtain ⟨rfl, rfl⟩ := pairCode_inj hab
    obtain ⟨rfl, rfl⟩ := pairCode_inj hcd
    exact ⟨_, _, rfl, hh.comp hh'⟩
  · obtain ⟨a, b, hab, hh⟩ := h (pairCode q r) (by simp [pairRule])
    obtain ⟨rfl, rfl⟩ := pairCode_inj hab
    simp only [opposite, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hop
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, rfl, .nest (Or.inl rfl) he hh hf⟩
    · exact ⟨_, _, rfl, .nest (Or.inr rfl) he hh hf⟩

private def balanceGrammar {V : Type*} [Encodable V] (E : List (WEdge V)) (p q : V) :
    Language.EncodedCFG Unit :=
  ⟨pairCode p q, balanceRules E (vertices E p q)⟩

private theorem balanceGrammar_sound {V : Type*} [Encodable V] (E : List (WEdge V)) (p q : V)
    (h : pairCode p q ∈ (balanceGrammar E p q).generating) : Balanced (edgeRel E) p q := by
  let f := genStep (balanceGrammar E p q).rules
  have hstep (n : ℕ) : ∀ i ∈ f^[n] [], ∃ a b, i = pairCode a b ∧ Balanced (edgeRel E) a b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      obtain ⟨r, hr, rfl, hh⟩ := mem_genStep.mp hi
      exact balanceRules_rhs hr (fun a ha => ih a (hh a ha))
  obtain ⟨a, b, he, hb⟩ := hstep _ _ h
  obtain ⟨rfl, rfl⟩ := pairCode_inj he
  exact hb

private theorem balanceGrammar_complete {V : Type*} [Encodable V] {E : List (WEdge V)}
    {p q a b : V} (h : Balanced (edgeRel E) a b) (ha : a ∈ vertices E p q) :
    pairCode a b ∈ (balanceGrammar E p q).generating := by
  let g := balanceGrammar E p q
  have addRule (x y : V) (rhs : List ℕ) (hr : pairRule x y rhs ∈ g.rules)
      (hg : ∀ i ∈ rhs, i ∈ g.generating) : pairCode x y ∈ g.generating := by
    apply genStep_generating_subset g
    refine mem_genStep.mpr ⟨pairRule x y rhs, hr, rfl, fun i hi => hg i ?_⟩
    simpa [pairRule] using hi
  induction h with
  | nil a =>
    refine addRule a a [] ?_ (by simp)
    simp only [g, balanceGrammar, balanceRules, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩))
  | @zero a b h =>
    exact addRule a b [] (by
      simp only [g, balanceGrammar, balanceRules, List.mem_append, List.mem_map, List.mem_filter]
      exact Or.inl (Or.inl (Or.inr ⟨(a, 0, b), ⟨h, rfl⟩, rfl⟩))) (by simp)
  | @comp a c b h hh ih ih' =>
    have hc := h.path.end_mem ha
    have hb := hh.path.end_mem hc
    refine addRule a b [pairCode a c, pairCode c b] ?_ ?_
    · simp only [g, balanceGrammar, balanceRules, List.mem_append, List.mem_map, List.mem_flatMap]
      exact Or.inl (Or.inr ⟨a, ha, c, hc, b, hb, rfl⟩)
    · simp [g, ih ha, ih' hc]
  | @nest z a c d b hz he h he' ih =>
    refine addRule a b [pairCode c d] ?_ (by simp [g, ih (edge_vertices he).2])
    simp only [g, balanceGrammar, balanceRules, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_filter]
    exact Or.inr ⟨(a, z, c), he, (d, -z, b), ⟨he', by
      change opposite z (-z) = true
      rcases hz with rfl | rfl <;> decide⟩, rfl⟩


private def sign (b : Bool) : ℤ :=
  if b then 1 else -1

private def charge (c : (Bool × ℕ)) : ℤ :=
  sign c.1 * (c.2 : ℤ)

private abbrev ChargedEdge (V : Type*) := V × (Bool × ℕ) × V

private def chargedRel {V : Type*} (E : List (ChargedEdge V)) (p : V) (w : ℤ) (q : V) : Prop :=
  ∃ c, (p, c, q) ∈ E ∧ charge c = w

private abbrev CounterState (V : Type*) := V × Option (Bool × ℕ)

private def real {V : Type*} (p : V) : CounterState V :=
  (p, none)

private def pending {V : Type*} (p : V) (s : Bool) (k : ℕ) : CounterState V :=
  (p, some (s, k))

private def potential {V : Type*} (p : CounterState V) : ℤ :=
  (p.2.map charge).getD 0

private def expandEdge {V : Type*} (e : ChargedEdge V) : List (WEdge (CounterState V)) :=
  (real e.1, 0, pending e.2.2 e.2.1.1 e.2.1.2) ::
    (pending e.2.2 e.2.1.1 0, 0, real e.2.2) ::
    (List.range e.2.1.2).map fun k =>
      (pending e.2.2 e.2.1.1 (k + 1), sign e.2.1.1, pending e.2.2 e.2.1.1 k)

private theorem expand_unit {V : Type*} {E : List (ChargedEdge V)}
    {p q : CounterState V} {w : ℤ} (h : edgeRel (E.flatMap expandEdge) p w q) :
    w = 0 ∨ w = 1 ∨ w = -1 := by
  obtain ⟨e, _, h⟩ := List.mem_flatMap.mp h
  simp only [expandEdge, List.mem_cons, List.mem_map] at h
  rcases h with h | h | ⟨_, _, h⟩
  · exact Or.inl (congrArg (fun a : WEdge (CounterState V) => a.2.1) h)
  · exact Or.inl (congrArg (fun a : WEdge (CounterState V) => a.2.1) h)
  · have hw : sign e.2.1.1 = w := congrArg (fun a : WEdge (CounterState V) => a.2.1) h
    exact Or.inr (hw ▸ (by cases e.2.1.1 <;> decide))

private theorem expand_edge_sound {V : Type*} {E : List (ChargedEdge V)}
    {p q : CounterState V} {w : ℤ} (h : edgeRel (E.flatMap expandEdge) p w q) :
    WeightedPath (chargedRel E) p.1 (w + potential q - potential p) q.1 := by
  obtain ⟨⟨a, ⟨s, k⟩, b⟩, he, h⟩ := List.mem_flatMap.mp h
  simp only [expandEdge, List.mem_cons, List.mem_map, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨j, hj, rfl, rfl, rfl⟩
  · simpa [real, pending, potential] using
      (WeightedPath.single ⟨(s, k), he, rfl⟩ :
        WeightedPath (chargedRel E) a (charge (s, k)) b)
  · simpa [real, pending, potential, charge] using
      (WeightedPath.nil b : WeightedPath (chargedRel E) b 0 b)
  · simpa [pending, potential, charge, Int.natCast_succ, mul_add, add_comm, add_assoc] using
      (WeightedPath.nil b : WeightedPath (chargedRel E) b 0 b)

private theorem expand_path_sound {V : Type*} {E : List (ChargedEdge V)}
    {p q : CounterState V} {w : ℤ} (h : WeightedPath (edgeRel (E.flatMap expandEdge)) p w q) :
    WeightedPath (chargedRel E) p.1 (w + potential q - potential p) q.1 := by
  induction h with
  | nil => simpa using (WeightedPath.nil p.1 : WeightedPath (chargedRel E) p.1 0 p.1)
  | tail _ he ih =>
    convert ih.comp (expand_edge_sound he) using 2
    omega

private theorem expand_edge_complete {V : Type*} {E : List (ChargedEdge V)}
    {p q : V} {w : ℤ} (h : chargedRel E p w q) :
    WeightedPath (edgeRel (E.flatMap expandEdge)) (real p) w (real q) := by
  obtain ⟨⟨s, k⟩, he, rfl⟩ := h
  let R := edgeRel (E.flatMap expandEdge)
  have hin {e : WEdge (CounterState V)} (hm : e ∈ expandEdge (p, (s, k), q)) :
      e ∈ E.flatMap expandEdge := List.mem_flatMap.mpr ⟨_, he, hm⟩
  have descend (j : ℕ) (hj : j ≤ k) :
      WeightedPath R (pending q s j) (charge (s, j)) (pending q s 0) := by
    induction j with
    | zero => simpa [charge] using (WeightedPath.nil (pending q s 0) :
        WeightedPath R (pending q s 0) 0 (pending q s 0))
    | succ j ih =>
      have ht : R (pending q s (j + 1)) (sign s) (pending q s j) :=
        hin (by
          simp only [expandEdge, List.mem_cons, List.mem_map, List.mem_range]
          exact Or.inr (Or.inr ⟨j, by omega, rfl⟩))
      simpa [charge, Int.natCast_succ, mul_add, add_comm] using
        (WeightedPath.single ht).comp (ih (by omega))
  have hfirst : R (real p) 0 (pending q s k) := hin (by simp [expandEdge])
  have hlast : R (pending q s 0) 0 (real q) := hin (by simp [expandEdge])
  simpa only [zero_add, add_zero] using
    ((WeightedPath.single hfirst).comp (descend k le_rfl)).tail hlast

private theorem expand_path_complete {V : Type*} {E : List (ChargedEdge V)}
    {p q : V} {w : ℤ} (h : WeightedPath (chargedRel E) p w q) :
    WeightedPath (edgeRel (E.flatMap expandEdge)) (real p) w (real q) := by
  induction h with
  | nil => exact .nil _
  | tail _ he ih => exact ih.comp (expand_edge_complete he)

private def reachesZero {V : Type*} [Encodable V] (E : List (ChargedEdge V)) (p q : V) : Bool :=
  !(balanceGrammar (E.flatMap expandEdge) (real p) (real q)).isEmptyB

private theorem reachesZero_iff {V : Type*} [Encodable V] (E : List (ChargedEdge V)) (p q : V) :
    reachesZero E p q = true ↔ WeightedPath (chargedRel E) p 0 q := by
  simp only [reachesZero, isEmptyB, Bool.not_not, Decidability.memB_iff, balanceGrammar]
  constructor
  · intro h
    have hw := (balanceGrammar_sound _ _ _ h).path
    simpa [real, potential] using expand_path_sound hw
  · intro h
    have hb := (balanced_iff_path expand_unit _ _).mpr (expand_path_complete h)
    exact balanceGrammar_complete hb (by simp [vertices])

section PrimitiveRecursive

open Cslib.Decidability

attribute [local fun_prop] Primrec
attribute [local fun_prop] Primrec.id Primrec.const Primrec.comp Primrec.pair
attribute [local fun_prop] Primrec.fst Primrec.snd Primrec.encode Primrec.not
attribute [local fun_prop] Primrec.list_length Primrec.list_range Primrec.option_some
attribute [local fun_prop] Primrec.sumInl Primrec.sumInr

private theorem prCons {A B : Type*} [Primcodable A] [Primcodable B] {f : A → B}
    {g : A → List B} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a :: g a) := Primrec.list_cons.comp hf hg

private theorem prAppend {A B : Type*} [Primcodable A] [Primcodable B] {f g : A → List B}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a ++ g a) := Primrec.list_append.comp hf hg

private theorem prBEq {A B : Type*} [Primcodable A] [Primcodable B]
    [BEq B] [LawfulBEq B] {f g : A → B} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a == g a) := by
  classical
  refine (Primrec.beq.comp hf hg).of_eq fun x => ?_
  apply Bool.eq_iff_iff.mpr
  simp

private theorem prAnd {A : Type*} [Primcodable A] {f g : A → Bool}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a && g a) := Primrec.and.comp hf hg

private theorem prOr {A : Type*} [Primcodable A] {f g : A → Bool}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a || g a) := Primrec.or.comp hf hg

private theorem prAdd {A : Type*} [Primcodable A] {f g : A → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a + g a) := Primrec.nat_add.comp hf hg

attribute [local fun_prop] prCons prAppend prBEq prAnd prOr prAdd

private theorem prMap {A B C : Type*} [Primcodable A] [Primcodable B] [Primcodable C]
    {l : A → List B} {f : A × B → C} (hl : Primrec l) (hf : Primrec f) :
    Primrec (fun x => (l x).map fun b => f (x, b)) :=
  Primrec.list_map hl hf.to₂

private theorem prFlatMap {A B C : Type*} [Primcodable A] [Primcodable B] [Primcodable C]
    {l : A → List B} {f : A × B → List C} (hl : Primrec l) (hf : Primrec f) :
    Primrec (fun x => (l x).flatMap fun b => f (x, b)) :=
  Primrec.list_flatMap hl hf.to₂

private theorem prFilter {A B : Type*} [Primcodable A] [Primcodable B]
    {l : A → List B} {f : A × B → Bool} (hl : Primrec l) (hf : Primrec f) :
    Primrec (fun x => (l x).filter fun b => f (x, b)) :=
  primrec_list_filter hf.to₂ hl

private theorem prAny {A B : Type*} [Primcodable A] [Primcodable B]
    {l : A → List B} {f : A × B → Bool} (hl : Primrec l) (hf : Primrec f) :
    Primrec (fun x => (l x).any fun b => f (x, b)) :=
  Primrec.list_any hl hf.to₂

attribute [local fun_prop] prMap prFlatMap prFilter prAny

private theorem prCond {A B : Type*} [Primcodable A] [Primcodable B] {c : A → Bool} {f g : A → B}
    (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => bif c a then f a else g a) := Primrec.cond hc hf hg

-- Match the outer list and Boolean operations before solving projections by composition.
local macro "primrec_steps" : tactic => `(tactic|
  (repeat' first
    | with_reducible assumption
    | unfold Primrec₂
    | with_reducible apply Primrec.list_map
    | with_reducible apply Primrec.list_flatMap
    | with_reducible apply primrec_list_filter
    | with_reducible apply Primrec.list_any
    | with_reducible apply prAppend
    | with_reducible apply prCons
    | with_reducible apply prCond
    | with_reducible apply Primrec.not.comp
    | with_reducible apply prAnd
    | with_reducible apply prOr
    | with_reducible apply prBEq
    | with_reducible apply prAdd
    | with_reducible apply Primrec.pair)
  <;> fun_prop)

private theorem prSign : Primrec sign := Primrec.dom_finite _

attribute [local fun_prop] prSign

set_option maxHeartbeats 450000 in
-- The four families of rules include a triple enumeration of vertices.
private theorem prBalanceGrammar {V : Type*} [Primcodable V] :
    Primrec (fun a : List (WEdge V) × V × V => balanceGrammar a.1 a.2.1 a.2.2) := by
  unfold balanceGrammar
  apply primrec₂_mk.comp
  · unfold pairCode
    fun_prop
  · unfold balanceRules vertices pairRule pairCode opposite
    primrec_steps

private theorem prReachesZero {X V : Type*} [Primcodable X] [Primcodable V]
    {g : X → List (ChargedEdge V)} {a b : X → V}
    (hg : Primrec g) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => reachesZero (g x) (a x) (b x)) := by
  have he : Primrec (expandEdge (V := V)) := by
    unfold expandEdge real pending
    primrec_steps
  have hr : Primrec (real (V := V)) := Primrec.id.pair (Primrec.const none)
  have h := (prFlatMap hg (he.comp Primrec.snd)).pair ((hr.comp ha).pair (hr.comp hb))
  exact Primrec.not.comp (primrec_isEmptyB.comp (prBalanceGrammar.comp h))

private abbrev Table := BuchiTransducer ℕ ℕ

private abbrev EdgeList (V A : Type*) := List (V × A × V)

private def graph {V A : Type*} (edges : EdgeList V A) : LTS V A where
  Tr p a q := (p, a, q) ∈ edges

private def enumerateEdges {V A : Type*} (verts : List V) (labels : List A)
    (test : V → A → V → Bool) : EdgeList V A :=
  verts.flatMap fun p => labels.flatMap fun a =>
    (verts.filter (test p a)).map fun q => (p, a, q)

private theorem mem_enumerateEdges {V A : Type*} {verts : List V} {labels : List A}
    {test : V → A → V → Bool} {p q : V} {a : A} :
    (p, a, q) ∈ enumerateEdges verts labels test ↔
      p ∈ verts ∧ a ∈ labels ∧ q ∈ verts ∧ test p a q = true := by
  simp [enumerateEdges]

private def stateNames (t : Table) : List ℕ :=
  t.initial :: (t.finalStates ++ t.edges.map Prod.fst ++ t.edges.map (fun e => e.2.2))

private theorem stateNames_iff (t : Table) (q : ℕ) : q ∈ stateNames t ↔ q ∈ t.states := by
  simp [BuchiTable.states, stateNames]

private theorem edge_states {t : Table} {p q : ℕ} {l : Label} (h : (p, l, q) ∈ t.edges) :
    p ∈ t.states ∧ q ∈ t.states := by
  constructor <;> rw [← stateNames_iff] <;> simp only [stateNames, List.mem_cons, List.mem_append]
  · exact Or.inr (Or.inl (Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)))
  · exact Or.inr (Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩))

private theorem path_to_raw {t : Table} {p q : t.states} {w : List Label} (h : Path t p w q) :
    (graph t.edges).MTr p.val w q.val := by
  induction h with
  | refl => exact .refl
  | stepL e _ ih => exact .stepL e ih

private theorem path_of_raw {t : Table} {p q : ℕ} {w : List Label}
    (h : (graph t.edges).MTr p w q) (hp : p ∈ t.states) :
    ∃ hq : q ∈ t.states, Path t ⟨p, hp⟩ w ⟨q, hq⟩ := by
  induction h with
  | refl => exact ⟨hp, .refl⟩
  | @stepL p l z w q e _ ih =>
    have hm := (edge_states e).2
    obtain ⟨hq, hh⟩ := ih hm
    have he : t.toBuchi.Tr ⟨p, hp⟩ l ⟨z, hm⟩ := e
    exact ⟨hq, .stepL he hh⟩

private def allBuffers (t : Table) : List (List ℕ) :=
  (buffers t).flatMap fun w => (List.range (w.length + 1)).map fun i => w.take i

private theorem boundedBuffer_iff (t : Table) (b : List ℕ) :
    b ∈ allBuffers t ↔ BoundedBuffer t b := by
  constructor
  · intro h
    obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    apply boundedBuffer_infix (b := w) ⟨[], w.drop i, by simp⟩
    simp only [buffers, List.mem_cons, List.mem_flatMap, List.mem_map] at hw
    rcases hw with rfl | ⟨e, he, j, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e, he, (e.2.1.1.take j), [], by
        simp⟩
  · rintro (rfl | ⟨e, he, u, v, hv⟩)
    · exact List.mem_flatMap.mpr ⟨[], by simp [buffers], List.mem_map.mpr ⟨0, by simp, rfl⟩⟩
    · have hs : e.2.1.1.drop u.length = b ++ v := by
        rw [← hv, List.append_assoc, List.drop_append]
        simp
      have hlen : u.length ≤ e.2.1.1.length := by
        rw [← hv]; simp
      refine List.mem_flatMap.mpr ⟨b ++ v, ?_, List.mem_map.mpr ⟨b.length, by simp, by simp⟩⟩
      simp only [buffers, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inr ⟨e, he, u.length, by omega, hs⟩

private theorem buffer_bounded {t : Table} {w : List ℕ} (h : w ∈ buffers t) :
    BoundedBuffer t w :=
  (boundedBuffer_iff t w).mp (List.mem_flatMap.mpr
    ⟨w, h, List.mem_map.mpr ⟨w.length, by simp, by simp⟩⟩)

private abbrev RawSync := ℕ × ℕ × Residual

private def raw {t : Table} (s : SyncState t) : RawSync :=
  (s.1.val, s.2.1.val, s.2.2)

private theorem raw_inj {t : Table} {a b : SyncState t} (h : raw a = raw b) : a = b :=
  Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Prod.ext (Subtype.ext (congrArg (fun s : RawSync => s.2.1) h))
      (congrArg (fun s : RawSync => s.2.2) h))

private def rawStates (t : Table) : List RawSync :=
  (stateNames t).flatMap fun p => (stateNames t).flatMap fun q =>
    (allBuffers t).flatMap fun b => [(p, q, [], b), (p, q, b, [])]

private theorem rawStates_iff {t : Table} {a : RawSync} :
    a ∈ rawStates t ↔ a.1 ∈ t.states ∧ a.2.1 ∈ t.states ∧ ValidResidual t a.2.2 := by
  rcases a with ⟨p, q, u, v⟩
  simp only [rawStates, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    stateNames_iff, boundedBuffer_iff, Prod.mk.injEq, ValidResidual]
  constructor
  · rintro ⟨p', hp, q', hq, b, hb, h | h⟩ <;> rcases h with ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨hp, hq, Or.inl rfl, hb, Or.inl rfl⟩
    · exact ⟨hp, hq, hb, Or.inl rfl, Or.inr rfl⟩
  · rintro ⟨hp, hq, hu, hv, h | h⟩
    · exact ⟨p, hp, q, hq, v, hv, Or.inl ⟨rfl, rfl, h, rfl⟩⟩
    · exact ⟨p, hp, q, hq, u, hu, Or.inr ⟨rfl, rfl, rfl, h⟩⟩

private def eqAligned (a b : Residual) (u v : List ℕ) : Bool :=
  (a.1 ++ u ++ b.2) == (a.2 ++ v ++ b.1)

private def syncTest (t : Table) (a : RawSync) (e : Move) (b : RawSync) : Bool :=
  bif e.1 then
    t.edges.any (fun z => z == (a.1, e.2, b.1)) &&
      (a.2.1 == b.2.1 && eqAligned a.2.2 b.2.2 e.2.1 [])
  else
    (a.1 == b.1) && (t.edges.any (fun z => z == (a.2.1, e.2, b.2.1)) &&
      eqAligned a.2.2 b.2.2 [] e.2.1)

private def syncEdges (t : Table) : EdgeList RawSync Move :=
  enumerateEdges (rawStates t) (t.edges.flatMap fun e => [(true, e.2.1), (false, e.2.1)])
    (syncTest t)

private theorem any_beq_iff {V : Type*} [BEq V] [LawfulBEq V] (l : List V) (a : V) :
    l.any (· == a) = true ↔ a ∈ l := by
  simp [List.any_eq_true]

private theorem sync_step_iff {t : Table} {a b : SyncState t} {e : Move}
    (ha : ValidResidual t a.2.2) :
    (graph (syncEdges t)).Tr (raw a) e (raw b) ↔ (syncLTS t).Tr a e b := by
  change (raw a, e, raw b) ∈ syncEdges t ↔ _
  rw [syncEdges, mem_enumerateEdges, rawStates_iff, rawStates_iff]
  have ha' : (raw a).1 ∈ t.states ∧ (raw a).2.1 ∈ t.states ∧ ValidResidual t (raw a).2.2 :=
    ⟨a.1.property, a.2.1.property, ha⟩
  rw [and_iff_right ha']
  rcases e with ⟨s, l⟩
  cases s with
  | false =>
    change (_ ∈ _ ∧ ((b.1.val ∈ t.states ∧ b.2.1.val ∈ t.states ∧ ValidResidual t b.2.2) ∧
      ((a.1.val == b.1.val) && (t.edges.any (· == (a.2.1.val, l, b.2.1.val)) &&
        eqAligned a.2.2 b.2.2 [] l.1)) = true)) ↔
      ValidResidual t b.2.2 ∧ a.1 = b.1 ∧
        (a.2.1.val, l, b.2.1.val) ∈ t.edges ∧ Aligned a.2.2 b.2.2 [] l.1
    simp only [b.1.prop, b.2.1.prop, true_and, Bool.and_eq_true, any_beq_iff,
      beq_iff_eq, eqAligned, Aligned, Subtype.ext_iff]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_flatMap.mpr
      ⟨(_, l, _), h.2.2.1, by simp⟩, h⟩⟩
  | true =>
    change (_ ∈ _ ∧ ((b.1.val ∈ t.states ∧ b.2.1.val ∈ t.states ∧ ValidResidual t b.2.2) ∧
      (t.edges.any (· == (a.1.val, l, b.1.val)) &&
        ((a.2.1.val == b.2.1.val) && eqAligned a.2.2 b.2.2 l.1 [])) = true)) ↔
      ValidResidual t b.2.2 ∧ (a.1.val, l, b.1.val) ∈ t.edges ∧
        a.2.1 = b.2.1 ∧ Aligned a.2.2 b.2.2 l.1 []
    simp only [b.1.prop, b.2.1.prop, true_and, Bool.and_eq_true, any_beq_iff,
      beq_iff_eq, eqAligned, Aligned, Subtype.ext_iff]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_flatMap.mpr
      ⟨(_, l, _), h.2.1, by simp⟩, h⟩⟩

private theorem sync_to_raw {t : Table} {a b : SyncState t} {w : List Move}
    (h : (syncLTS t).MTr a w b) (ha : ValidResidual t a.2.2) :
    (graph (syncEdges t)).MTr (raw a) w (raw b) := by
  induction h with
  | refl => exact .refl
  | stepL he _ ih => exact .stepL ((sync_step_iff ha).mpr he) (ih he.1)

private theorem sync_of_raw {t : Table} {a : SyncState t} {b : RawSync} {w : List Move}
    (h : (graph (syncEdges t)).MTr (raw a) w b) (ha : ValidResidual t a.2.2) :
    ∃ b' : SyncState t, raw b' = b ∧ (syncLTS t).MTr a w b' := by
  generalize heq : raw a = a₀ at h
  induction h generalizing a with
  | refl => exact ⟨a, heq, .refl⟩
  | @stepL x e y w z he _ ih =>
    have hym : y ∈ rawStates t := (mem_enumerateEdges.mp he).2.2.1
    obtain ⟨hp, hq, hv⟩ := rawStates_iff.mp hym
    let y' : SyncState t := (⟨y.1, hp⟩, ⟨y.2.1, hq⟩, y.2.2)
    have hy' : raw y' = y := by rcases y with ⟨_, _, _⟩; rfl
    obtain ⟨c, hc, htail⟩ := ih hv hy'
    have hm : (graph (syncEdges t)).Tr (raw a) e (raw y') := by rwa [heq, hy']
    exact ⟨c, hc, .stepL ((sync_step_iff ha).mp hm) htail⟩

private def plainEdges {V A : Type*} (g : EdgeList V A) : List (ChargedEdge V) :=
  g.map fun e => (e.1, (true, 0), e.2.2)

private def plainReach {V A : Type*} [Encodable V] (g : EdgeList V A) (p q : V) : Bool :=
  reachesZero (plainEdges g) p q

private theorem plainReach_iff {V A : Type*} [Encodable V] (g : EdgeList V A) (p q : V) :
    plainReach g p q = true ↔ ∃ w, (graph g).MTr p w q := by
  rw [plainReach, reachesZero_iff]
  constructor
  · intro h
    generalize he : (0 : ℤ) = n at h
    clear he
    induction h with
    | nil => exact ⟨[], .refl⟩
    | @tail r q c d _ hd ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨a, m, _⟩ := hd
      obtain ⟨⟨r', l, q'⟩, hl, h⟩ := List.mem_map.mp m
      obtain ⟨rfl, hh⟩ := Prod.mk.inj h
      obtain ⟨_, rfl⟩ := Prod.mk.inj hh
      exact ⟨w ++ [l], hw.stepR _ hl⟩
  · rintro ⟨w, hw⟩
    induction hw with
    | refl => exact .nil _
    | @stepL r l q u s he _ ih =>
      have ht : chargedRel (plainEdges g) r 0 q :=
        ⟨(true, 0), List.mem_map.mpr ⟨(r, l, q), he, rfl⟩, rfl⟩
      simpa only [zero_add] using (WeightedPath.single ht).comp ih

private def through {V A : Type*} [Encodable V] (g : EdgeList V A) (p : V)
    (f : A → Bool) : Bool :=
  g.any fun e => f e.2.1 && (plainReach g p e.1 && plainReach g e.2.2 p)

private theorem through_iff {V A : Type*} [Encodable V] (g : EdgeList V A) (p : V)
    (f : A → Bool) : through g p f = true ↔ ∃ w, (graph g).MTr p w p ∧ ∃ a ∈ w, f a = true := by
  simp only [through, List.any_eq_true, Bool.and_eq_true, plainReach_iff]
  constructor
  · rintro ⟨⟨q, a, r⟩, ha, hfa, ⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨u ++ a :: v, hu.comp _ (.stepL ha hv), a, by simp, hfa⟩
  · rintro ⟨w, hw, a, ha, hfa⟩
    obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp ha
    obtain ⟨q, hq, htail⟩ := (LTS.MTr.append_iff _).mp hw
    obtain ⟨r, hr, hv⟩ := LTS.MTr.cons_iff.mp htail
    exact ⟨(q, a, r), hr, hfa, ⟨u, hq⟩, ⟨v, hv⟩⟩

private theorem tape_ne_nil {project : Label → List ℕ} {w : List Label} :
    tape project w ≠ [] ↔ ∃ e ∈ w, project e ≠ [] := by
  simp [tape, List.flatten_eq_nil_iff, List.mem_map]

private theorem graph_mono {V A : Type*} {g g' : EdgeList V A} (hg : g ⊆ g')
    {p q : V} {w : List A} (h : (graph g).MTr p w q) : (graph g').MTr p w q := by
  induction h with
  | refl => exact .refl
  | stepL he _ ih => exact .stepL (hg he) ih

private theorem graph_filter_iff {V A : Type*} {g : EdgeList V A} {f : V × A × V → Bool}
    (test : A → Bool) (hf : ∀ e, f e = test e.2.1) {p q : V} {w : List A} :
    (graph (g.filter f)).MTr p w q ↔ (graph g).MTr p w q ∧ ∀ a ∈ w, test a = true := by
  constructor
  · intro h
    induction h with
    | refl => simp
    | @stepL p a q w r he _ ih =>
      have hm := List.mem_filter.mp he
      refine ⟨.stepL hm.1 ih.1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · simpa [hf] using hm.2
      · exact ih.2 _ hb
  · rintro ⟨h, hv⟩
    induction h with
    | refl => exact .refl
    | @stepL p a q w r he _ ih =>
      exact .stepL (List.mem_filter.mpr ⟨he, by simpa [hf] using hv a (by simp)⟩)
        (ih fun b hb => hv b (List.mem_cons_of_mem _ hb))

private def productive {V : Type*} [Encodable V] (g : EdgeList V Label) (p : V) : Bool :=
  through g p (fun l => !(l.1 == [])) && through g p (fun l => !(l.2 == []))

private theorem productive_iff {V : Type*} [Encodable V] (g : EdgeList V Label) (p : V) :
    productive g p = true ↔ ∃ v, (graph g).MTr p v p ∧
      tape Prod.fst v ≠ [] ∧ tape Prod.snd v ≠ [] := by
  simp only [productive, Bool.and_eq_true, through_iff, Bool.not_eq_true', beq_eq_false_iff_ne,
    tape_ne_nil]
  constructor
  · rintro ⟨⟨u, hu, a, ha, ha'⟩, ⟨v, hv, b, hb, hb'⟩⟩
    exact ⟨u ++ v, hu.comp _ hv, ⟨a, List.mem_append_left _ ha, ha'⟩,
      ⟨b, List.mem_append_right _ hb, hb'⟩⟩
  · rintro ⟨v, hv, ha, hb⟩
    exact ⟨⟨v, hv, ha⟩, ⟨v, hv, hb⟩⟩

private def liveTest (t : Table) (q : ℕ) : Bool :=
  t.finalStates.any fun p => plainReach t.edges q p && productive t.edges p

private theorem liveTest_iff {t : Table} (q : t.states) :
    liveTest t q.val = true ↔ Live t q := by
  simp only [liveTest, List.any_eq_true, Bool.and_eq_true, plainReach_iff, productive_iff]
  constructor
  · rintro ⟨p, hp, ⟨u, hu⟩, v, hv, hi, ho⟩
    obtain ⟨hps, hu'⟩ := path_of_raw hu q.prop
    obtain ⟨_, hv'⟩ := path_of_raw hv hps
    exact ⟨⟨p, hps⟩, hp, u, v, hu', hv', hi, ho⟩
  · rintro ⟨p, hp, u, v, hu, hv, hi, ho⟩
    exact ⟨p.val, hp, ⟨u, path_to_raw hu⟩, v, path_to_raw hv, hi, ho⟩

private def allowed (marked : Bool) (e : Move) : Bool :=
  marked || e.1 || (e.2.2 == [])

private def syncLoop (t : Table) (p : RawSync) (marked : Bool) : Bool :=
  let g := (syncEdges t).filter fun e => allowed marked e.2.1
  through g p (fun l => l.1 && !(l.2.1 == [])) &&
    through g p (fun l => l.1 && !(l.2.2 == []))

private theorem syncLoop_raw_iff {t : Table} (p : RawSync) (marked : Bool) :
    syncLoop t p marked = true ↔ ∃ w, (graph (syncEdges t)).MTr p w p ∧
      (∀ e ∈ w, allowed marked e = true) ∧
      tape Prod.fst (leftTrace w) ≠ [] ∧ tape Prod.snd (leftTrace w) ≠ [] := by
  simp only [syncLoop, Bool.and_eq_true, through_iff,
    graph_filter_iff (allowed marked) (fun _ => rfl), Bool.not_eq_true', beq_eq_false_iff_ne,
    tape_ne_nil]
  have hleft (w : List Move) (f : Label → List ℕ) :
      (∃ e ∈ leftTrace w, f e ≠ []) ↔ ∃ e ∈ w, e.1 = true ∧ f e.2 ≠ [] := by
    simp only [leftTrace, List.mem_filterMap]
    constructor
    · rintro ⟨a, ⟨⟨b, l⟩, hb, he⟩, hn⟩
      cases b with
      | false => simp at he
      | true =>
        have h : l = a := Option.some.inj he
        subst l
        exact ⟨(true, a), hb, rfl, hn⟩
    · rintro ⟨⟨b, l⟩, hb, rfl, hl⟩
      exact ⟨l, ⟨(true, l), hb, rfl⟩, hl⟩
  simp only [hleft]
  constructor
  · rintro ⟨⟨u, ⟨hu, hgu⟩, a, ha, hca⟩, ⟨v, ⟨hv, hgv⟩, b, hb, hcb⟩⟩
    exact ⟨u ++ v, hu.comp _ hv, fun e he => (List.mem_append.mp he).elim (hgu e) (hgv e),
      ⟨a, List.mem_append_left _ ha, hca⟩, ⟨b, List.mem_append_right _ hb, hcb⟩⟩
  · rintro ⟨w, hw, hg, ha, hb⟩
    exact ⟨⟨w, ⟨hw, hg⟩, ha⟩, ⟨w, ⟨hw, hg⟩, hb⟩⟩

private theorem allowed_iff {w : List Move} {marked : Bool} :
    (∀ e ∈ w, allowed marked e = true) ↔ marked = true ∨ tape Prod.snd (rightTrace w) = [] := by
  cases marked with
  | true => simp [allowed]
  | false =>
    simp only [Bool.false_eq_true, false_or, allowed, Bool.false_or, Bool.or_eq_true, beq_iff_eq]
    constructor
    · intro h
      by_contra hn
      obtain ⟨l, hl, hne⟩ := tape_ne_nil.mp hn
      obtain ⟨⟨d, a⟩, he, hopt⟩ := List.mem_filterMap.mp hl
      cases d with
      | true => simp at hopt
      | false =>
        have hl' : a = l := by simpa [rightTrace] using hopt
        subst a
        exact hne ((h (false, l) he).resolve_left Bool.false_ne_true)
    · intro h ⟨d, l⟩ hm
      cases d with
      | true => exact Or.inl rfl
      | false =>
        apply Or.inr
        by_contra hl
        exact (tape_ne_nil.mpr ⟨l, List.mem_filterMap.mpr ⟨(false, l), hm, rfl⟩, hl⟩) h

private def Marked (c : ℕ) (old : Bool) (n : ℕ) (new : Bool) (w : List ℕ) : Prop :=
  if old then new = true ∧ n = 0 else if new then w[n]? = some c else n = w.length

private def markTest (c : ℕ) (old : Bool) (n : ℕ) (new : Bool) (w : List ℕ) : Bool :=
  bif old then new && (n == 0) else bif new then w[n]? == some c else n == w.length

private theorem markTest_iff (c : ℕ) (d : Bool) (n : ℕ) (e : Bool) (w : List ℕ) :
    markTest c d n e w = true ↔ Marked c d n e w := by
  cases d <;> cases e <;> simp [markTest, Marked]

private theorem marked_nil {c n : ℕ} {d e : Bool} :
    Marked c d n e [] ↔ d = e ∧ n = 0 := by
  cases d <;> cases e <;> simp [Marked]

private theorem marked_bound {c n : ℕ} {d e : Bool} {w : List ℕ}
    (h : Marked c d n e w) : n ≤ w.length := by
  cases d <;> cases e <;> simp [Marked] at h
  · simp [h]
  · by_contra! hn
    simp [List.getElem?_eq_none (by omega : w.length ≤ n)] at h
  · simp [h]

private theorem marked_append {c n : ℕ} {d e : Bool} {u v : List ℕ} :
    Marked c d n e (u ++ v) ↔ ∃ m k f, m + k = n ∧
      Marked c d m f u ∧ Marked c f k e v := by
  cases d <;> cases e <;> simp only [Marked, Bool.false_eq_true, ↓reduceIte, true_and]
  · constructor
    · intro h
      exact ⟨u.length, v.length, false, by simpa using h.symm, rfl, rfl⟩
    · rintro ⟨m, k, f, rfl, hu, hv⟩
      cases f <;> simp_all [List.length_append]
  · constructor
    · intro h
      by_cases hi : n < u.length
      · exact ⟨n, 0, true, by simp, by simpa [List.getElem?_append_left hi] using h, by simp⟩
      · have hl : u.length ≤ n := Nat.le_of_not_gt hi
        exact ⟨u.length, n - u.length, false, by omega, by simp,
          by simpa [List.getElem?_append_right hl] using h⟩
    · rintro ⟨m, k, f, rfl, hu, hv⟩
      cases f with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hu hv
        subst m
        simpa [List.getElem?_append_right (Nat.le_add_right _ _)] using hv
      | true =>
        simp only [↓reduceIte] at hu hv
        subst k
        have hm : m < u.length := by
          by_contra! hn
          simp [List.getElem?_eq_none hn] at hu
        simpa [List.getElem?_append_left hm] using hu
  · simp
  · constructor
    · intro h
      exact ⟨0, 0, true, by simpa using h.symm, by simp, by simp⟩
    · rintro ⟨m, k, f, rfl, hf, hg⟩
      simp_all

private def flags : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

private theorem mem_flags (f : Bool × Bool) : f ∈ flags := by
  obtain ⟨d, e⟩ := f
  cases d <;> cases e <;> decide

private abbrev MarkState (V : Type*) := V × Bool × Bool

private def markMove (a b : ℕ) (e : Move) (f h : Bool × Bool) (n : ℕ) : Bool :=
  bif e.1 then (f.2 == h.2) && markTest a f.1 n h.1 e.2.2
  else (f.1 == h.1) && markTest b f.2 n h.2 e.2.2

private def markEdges {V : Type*} (g : EdgeList V Move) (a b : ℕ) :
    List (ChargedEdge (MarkState V)) :=
  g.flatMap fun e => flags.flatMap fun f => flags.flatMap fun h =>
    ((List.range (e.2.1.2.2.length + 1)).filter (markMove a b e.2.1 f h)).map fun n =>
      ((e.1, f), (e.2.1.1, n), (e.2.2, h))

private def leftOut (w : List Move) : List ℕ := tape Prod.snd (leftTrace w)

private def rightOut (w : List Move) : List ℕ := tape Prod.snd (rightTrace w)

private theorem leftOut_append (u v : List Move) : leftOut (u ++ v) = leftOut u ++ leftOut v := by
  simp only [leftOut, leftTrace, List.filterMap_append, tape_append]

private theorem rightOut_append (u v : List Move) :
    rightOut (u ++ v) = rightOut u ++ rightOut v := by
  simp only [rightOut, rightTrace, List.filterMap_append, tape_append]

private theorem marked_edge_iff {V : Type*} {g : EdgeList V Move} {a b : ℕ}
    {p q : MarkState V} {z : ℤ} :
    chargedRel (markEdges g a b) p z q ↔
      ∃ e, (graph g).Tr p.1 e q.1 ∧ ∃ m n,
        Marked a p.2.1 m q.2.1 (leftOut [e]) ∧
        Marked b p.2.2 n q.2.2 (rightOut [e]) ∧ (m : ℤ) - n = z := by
  rcases p with ⟨p, f, j⟩
  rcases q with ⟨q, h, k⟩
  simp only [chargedRel, markEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, mem_flags, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨c, ⟨⟨r, ⟨s, l⟩, v⟩, he, x, y, n, ⟨_, htest⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
    refine ⟨(s, l), he, ?_⟩
    cases s with
    | false =>
      simp only [markMove, Bool.cond_false, Bool.and_eq_true, beq_iff_eq, markTest_iff] at htest
      exact ⟨0, n, marked_nil.mpr ⟨htest.1, rfl⟩, by
        simpa [rightOut, rightTrace, tape] using htest.2, by simp [charge, sign]⟩
    | true =>
      simp only [markMove, Bool.cond_true, Bool.and_eq_true, beq_iff_eq, markTest_iff] at htest
      exact ⟨n, 0, by simpa [leftOut, leftTrace, tape] using htest.2,
        marked_nil.mpr ⟨htest.1, rfl⟩, by simp [charge, sign]⟩
  · rintro ⟨⟨s, l⟩, he, m, n, hm, hn, rfl⟩
    cases s with
    | false =>
      change Marked a f m h [] at hm
      obtain ⟨rfl, rfl⟩ := marked_nil.mp hm
      have ht : Marked b j n k l.2 := by simpa [rightOut, rightTrace, tape] using hn
      exact ⟨(false, n), ⟨(p, (false, l), q), he, (f, j), (f, k), n,
        ⟨Nat.lt_succ_of_le (marked_bound ht), by simp [markMove, markTest_iff, ht]⟩,
        ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, by simp [charge, sign]⟩
    | true =>
      change Marked b j n k [] at hn
      obtain ⟨rfl, rfl⟩ := marked_nil.mp hn
      have ht : Marked a f m h l.2 := by simpa [leftOut, leftTrace, tape] using hm
      exact ⟨(true, m), ⟨(p, (true, l), q), he, (f, j), (h, j), m,
        ⟨Nat.lt_succ_of_le (marked_bound ht), by simp [markMove, markTest_iff, ht]⟩,
        ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, by simp [charge, sign]⟩

private theorem marked_path_iff {V : Type*} {g : EdgeList V Move} {a b : ℕ}
    {p q : MarkState V} {z : ℤ} :
    WeightedPath (chargedRel (markEdges g a b)) p z q ↔
      ∃ w, (graph g).MTr p.1 w q.1 ∧ ∃ m n,
        Marked a p.2.1 m q.2.1 (leftOut w) ∧ Marked b p.2.2 n q.2.2 (rightOut w) ∧
        (m : ℤ) - n = z := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], .refl, 0, 0, marked_nil.mpr ⟨rfl, rfl⟩,
        marked_nil.mpr ⟨rfl, rfl⟩, rfl⟩
    | tail _ he ih =>
      obtain ⟨w, hw, i, j, hi, hj, hz⟩ := ih
      obtain ⟨e, h, m, n, hm, hn, he'⟩ := marked_edge_iff.mp he
      refine ⟨w ++ [e], hw.stepR _ h, i + m, j + n, ?_, ?_, by omega⟩
      · rw [leftOut_append]
        exact marked_append.mpr ⟨i, m, _, rfl, hi, hm⟩
      · rw [rightOut_append]
        exact marked_append.mpr ⟨j, n, _, rfl, hj, hn⟩
  · rintro ⟨w, hw, m, n, hm, hn, rfl⟩
    generalize hp : p.1 = x at hw
    generalize hq : q.1 = y at hw
    induction hw generalizing p q m n with
    | refl =>
      obtain ⟨hl, rfl⟩ := marked_nil.mp hm
      obtain ⟨hr, rfl⟩ := marked_nil.mp hn
      have h : p = q := Prod.ext (hp.trans hq.symm) (Prod.ext hl hr)
      subst q
      exact .nil _
    | @stepL x e y w z he hw ih =>
      have hl : leftOut (e :: w) = leftOut [e] ++ leftOut w := leftOut_append [e] w
      have hr : rightOut (e :: w) = rightOut [e] ++ rightOut w := rightOut_append [e] w
      rw [hl, marked_append] at hm
      rw [hr, marked_append] at hn
      obtain ⟨i, j, f, rfl, hi, hj⟩ := hm
      obtain ⟨k, l, g', rfl, hk, hl⟩ := hn
      let mid : MarkState V := (y, f, g')
      have hfirst : chargedRel (markEdges g a b) p ((i : ℤ) - k) mid :=
        marked_edge_iff.mpr ⟨e, hp ▸ he, _, _, hi, hk, rfl⟩
      have hlast := ih (p := mid) (q := q) (m := j) (n := l) hj hl rfl hq
      convert (WeightedPath.single hfirst).comp hlast using 2
      omega

private def bridgeEdges {V W : Type*} (g : List (ChargedEdge V)) (h : List (ChargedEdge W))
    (p : V) (q : W) : List (ChargedEdge (V ⊕ W)) :=
  (g.map fun e => (Sum.inl e.1, e.2.1, Sum.inl e.2.2)) ++
    (Sum.inl p, (true, 0), Sum.inr q) ::
      h.map fun e => (Sum.inr e.1, e.2.1, Sum.inr e.2.2)

private theorem bridge_step_iff {V W : Type*} {g : List (ChargedEdge V)}
    {h : List (ChargedEdge W)} {p : V} {q : W} (a b : V ⊕ W) (w : ℤ) :
    chargedRel (bridgeEdges g h p q) a w b ↔ match a, b with
      | .inl x, .inl y => chargedRel g x w y
      | .inl x, .inr y => x = p ∧ y = q ∧ w = 0
      | .inr _, .inl _ => False
      | .inr x, .inr y => chargedRel h x w y := by
  cases a <;> cases b <;>
    simp only [chargedRel, bridgeEdges, List.mem_append, List.mem_map, List.mem_cons,
      Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      and_false, false_and, false_or, charge, sign] <;> grind

private theorem bridge_sound {V W : Type*} {g : List (ChargedEdge V)} {h : List (ChargedEdge W)}
    {p r : V} {q : W} {s : V ⊕ W} {n : ℤ}
    (hw : WeightedPath (chargedRel (bridgeEdges g h p q)) (.inl r) n s) :
    match s with
    | .inl u => WeightedPath (chargedRel g) r n u
    | .inr v => ∃ m k, m + k = n ∧ WeightedPath (chargedRel g) r m p ∧
        WeightedPath (chargedRel h) q k v := by
  induction hw with
  | nil => exact .nil _
  | @tail s t n z _ he ih =>
    cases s with
    | inl s =>
      cases t with
      | inl t => exact ih.tail ((bridge_step_iff _ _ _).mp he)
      | inr t =>
        obtain ⟨rfl, rfl, rfl⟩ := (bridge_step_iff _ _ _).mp he
        exact ⟨n, 0, rfl, ih, .nil _⟩
    | inr s =>
      cases t with
      | inl t => exact False.elim ((bridge_step_iff _ _ _).mp he)
      | inr t =>
        obtain ⟨m, k, rfl, hp, hq⟩ := ih
        exact ⟨m, k + z, (add_assoc _ _ _).symm, hp, hq.tail ((bridge_step_iff _ _ _).mp he)⟩

private theorem WeightedPath.map {V W : Type*} {e : V → ℤ → V → Prop}
    {e' : W → ℤ → W → Prop} {p q : V} {n : ℤ} (h : WeightedPath e p n q)
    (f : V → W) (hf : ∀ ⦃a b z⦄, e a z b → e' (f a) z (f b)) :
    WeightedPath e' (f p) n (f q) := by
  induction h with
  | nil => exact .nil _
  | tail _ he ih => exact ih.tail (hf he)

private theorem bridge_complete {V W : Type*} {g : List (ChargedEdge V)} {h : List (ChargedEdge W)}
    {p r : V} {q s : W} {m n : ℤ} (h₁ : WeightedPath (chargedRel g) r m p)
    (h₂ : WeightedPath (chargedRel h) q n s) :
    WeightedPath (chargedRel (bridgeEdges g h p q)) (.inl r) (m + n) (.inr s) := by
  have hl := h₁.map (e' := chargedRel (bridgeEdges g h p q)) Sum.inl
    (fun {_ _ _} he => (bridge_step_iff _ _ _).mpr he)
  have hr := h₂.map (e' := chargedRel (bridgeEdges g h p q)) Sum.inr
    (fun {_ _ _} he => (bridge_step_iff _ _ _).mpr he)
  have hlink : chargedRel (bridgeEdges g h p q) (Sum.inl p) 0 (Sum.inr q) :=
    (bridge_step_iff _ _ _).mpr ⟨rfl, rfl, rfl⟩
  simpa only [add_zero] using (hl.tail hlink).comp hr

private def rightEdges (t : Table) : EdgeList ℕ Move :=
  t.edges.map fun e => (e.1, (false, e.2.1), e.2.2)

private theorem right_edges_sound {t : Table} {p q : ℕ} {w : List Move}
    (h : (graph (rightEdges t)).MTr p w q) :
    (graph t.edges).MTr p (rightTrace w) q ∧ leftOut w = [] := by
  induction h with
  | refl => exact ⟨.refl, rfl⟩
  | @stepL p a q w r he ht ih =>
    obtain ⟨⟨p', l, q'⟩, h, he⟩ := List.mem_map.mp he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨.stepL h ih.1, ih.2⟩

private theorem right_edges_complete {t : Table} {p q : ℕ} {w : List Label}
    (h : (graph t.edges).MTr p w q) :
    (graph (rightEdges t)).MTr p (w.map fun a => (false, a)) q ∧
      rightTrace (w.map fun a => (false, a)) = w ∧ leftOut (w.map fun a => (false, a)) = [] := by
  induction h with
  | refl => exact ⟨.refl, rfl, rfl⟩
  | @stepL p a q w r he ht ih =>
    refine ⟨.stepL (List.mem_map.mpr ⟨(p, a, q), he, rfl⟩) ih.1, ?_, ih.2.2⟩
    change a :: rightTrace (w.map fun a => (false, a)) = a :: w
    rw [ih.2.1]

private def markedTest (t : Table) (p : RawSync) (flag : Bool) (r a b : ℕ) : Bool :=
  reachesZero
    (bridgeEdges (markEdges (syncEdges t) a b) (markEdges (rightEdges t) a b)
      (p, true, flag) (p.2.1, true, flag))
    (.inl ((t.initial, t.initial, [], []), false, false)) (.inr (r, true, true))

private theorem markedTest_iff {t : Table} (p : RawSync) (flag : Bool) (r a b : ℕ) :
    markedTest t p flag r a b = true ↔
      ∃ u v i j k, (graph (syncEdges t)).MTr (t.initial, t.initial, [], []) u p ∧
        (leftOut u)[i]? = some a ∧ Marked b false j flag (rightOut u) ∧
        (graph t.edges).MTr p.2.1 v r ∧ Marked b flag k true (tape Prod.snd v) ∧ j + k = i := by
  rw [markedTest, reachesZero_iff]
  constructor
  · intro h
    obtain ⟨l, s, hs, ha, hb⟩ := bridge_sound h
    obtain ⟨u, hu, i, j, hi, hj, hl⟩ := marked_path_iff.mp ha
    obtain ⟨v, hv, m, k, hm, hk, hr⟩ := marked_path_iff.mp hb
    have hm' : m = 0 := hm.2
    exact ⟨u, rightTrace v, i, j, k, hu, hi, hj, (right_edges_sound hv).1, hk, by omega⟩
  · rintro ⟨u, v, i, j, k, hu, hi, hj, hv, hk, he⟩
    obtain ⟨hv', hvr, hvl⟩ := right_edges_complete hv
    have hx : WeightedPath (chargedRel (markEdges (syncEdges t) a b))
        ((t.initial, t.initial, [], []), false, false) (↑i - ↑j) (p, true, flag) :=
      marked_path_iff.mpr ⟨u, hu, i, j, hi, hj, rfl⟩
    have hy : WeightedPath (chargedRel (markEdges (rightEdges t) a b))
        (p.2.1, true, flag) ((0 : ℤ) - k) (r, true, true) := by
      apply marked_path_iff.mpr
      exact ⟨_, hv', 0, k, ⟨rfl, rfl⟩, by simpa only [rightOut, hvr] using hk, rfl⟩
    have hh := bridge_complete hx hy
    rwa [show (i : ℤ) - j + (0 - k) = 0 by omega] at hh

private def outputLetters (t : Table) : List ℕ :=
  t.edges.flatMap fun e => e.2.1.2

private theorem output_letter {t : Table} {p q : t.states} {w : List Label} {a : ℕ}
    (h : Path t p w q) (ha : a ∈ tape Prod.snd w) : a ∈ outputLetters t := by
  induction h with
  | refl => simp [tape] at ha
  | @stepL p l q w r he ht ih =>
    simp only [tape, List.map_cons, List.flatten_cons, List.mem_append] at ha
    exact ha.elim (fun ha => List.mem_flatMap.mpr ⟨(p.val, l, q.val), he, ha⟩) ih

private def badTest (t : Table) : Bool :=
  (rawStates t).any fun p =>
    (p.2.2.1 == []) && (t.finalStates.any (· == p.1)) &&
      ([false, true] : List Bool).any fun flag =>
        syncLoop t p flag && (stateNames t).any fun r =>
          liveTest t r && (outputLetters t).any fun a =>
            (outputLetters t).any fun b => !(a == b) && markedTest t p flag r a b

private theorem badTest_iff (t : Table) : badTest t = true ↔ Bad t := by
  simp only [badTest, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne, stateNames_iff]
  let init : SyncState t := (startState t, startState t, [], [])
  have hinit : ValidResidual t init.2.2 := ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  constructor
  · rintro ⟨p, hp, ⟨hn, p', ha, he⟩, flag, _, hloop, r, hr, hl, a, _, b, _, hab, hmark⟩
    obtain ⟨u, v, i, j, k, hu, hia, hj, hv, hk, hsum⟩ := (markedTest_iff _ _ _ _ _).mp hmark
    obtain ⟨dest, hdest, hu'⟩ := sync_of_raw (a := init) hu hinit
    obtain ⟨_, _, hvalid⟩ := rawStates_iff.mp hp
    subst p
    have hz : dest.2.2.1 = [] := hn
    have hval : ValidResidual t dest.2.2 := hvalid
    obtain ⟨w, hw, hallow, hpi, hpo⟩ := (syncLoop_raw_iff (raw dest) flag).mp hloop
    obtain ⟨last, hlast, hw'⟩ := sync_of_raw hw hval
    have heq := raw_inj hlast
    subst last
    obtain ⟨hls, hrs, hmatch⟩ := sync_sound hu' hinit
    obtain ⟨hlp, hrp, hmatch'⟩ := sync_sound hw' hval
    obtain ⟨rprop, htail⟩ := path_of_raw (p := dest.2.1.val) hv dest.2.1.prop
    have ho : (tape Prod.snd (rightTrace u ++ v))[i]? = some b := by
      rw [tape_append]
      exact marked_append.mpr ⟨j, k, flag, hsum, hj, hk⟩
    apply PairLasso.bad
    refine {
      p := dest.1
      q := dest.2.1
      r := ⟨r, rprop⟩
      stem := leftTrace u
      loop := leftTrace w
      otherStem := rightTrace u
      otherLoop := rightTrace w
      exit := v
      buffer := dest.2.2.2
      stemPath := hls
      loopPath := hlp
      otherStemPath := hrs
      otherLoopPath := hrp
      exitPath := htail
      accepting := ?_
      inputProgress := hpi
      outputProgress := hpo
      stemMatch := ?_
      loopMatch := ?_
      live := (liveTest_iff ⟨r, rprop⟩).mp hl
      mismatch := ⟨i, a, b, hab, hia, ho, ?_⟩
    }
    · rw [he] at ha
      exact ha
    · simpa [Aligned, init, hz] using hmatch.symm
    · simpa [Aligned, hz] using hmatch'.symm
    · rcases allowed_iff.mp hallow with h | h
      · left
        subst flag
        have hj' : (rightOut u)[j]? = some b := hj
        have hk' : k = 0 := hk.2
        have hlt : j < (rightOut u).length := by
          by_contra! hn
          simp [List.getElem?_eq_none hn] at hj'
        exact (by omega : i = j) ▸ hlt
      · exact Or.inr h
  · intro h
    obtain ⟨w, hbuf⟩ := bad_pairLasso h
    let dest : SyncState t := (w.p, w.q, [], w.buffer)
    have hval : ValidResidual t dest.2.2 :=
      ⟨Or.inl rfl, buffer_bounded hbuf, Or.inl rfl⟩
    obtain ⟨u, hu, hlu, hru⟩ := sync_complete (a := init) (b := dest)
      w.stemPath w.otherStemPath hinit hval (by simpa [Aligned, init, dest] using w.stemMatch.symm)
    obtain ⟨v, hv, hlv, hrv⟩ := sync_complete (a := dest) (b := dest)
      w.loopPath w.otherLoopPath hval hval (by simpa [Aligned, dest] using w.loopMatch.symm)
    obtain ⟨i, a, b, hab, hia, hib, hs⟩ := w.mismatch
    have hb' : Marked b false i true
        (tape Prod.snd w.otherStem ++ tape Prod.snd w.exit) := by
      rw [← tape_append]
      exact hib
    obtain ⟨j, k, flag, hsum, hj, hk⟩ := marked_append.mp hb'
    have hquiet : flag = true ∨ tape Prod.snd w.otherLoop = [] := by
      rcases hs with he | he
      · left
        cases flag with
        | true => rfl
        | false =>
          have hf : j = (tape Prod.snd w.otherStem).length := hj
          omega
      · exact Or.inr he
    have hma := (markedTest_iff (t := t) (raw dest) flag w.r.val a b).mpr
      ⟨u, w.exit, i, j, k, sync_to_raw hu hinit, by simpa [leftOut, hlu] using hia,
        by simpa [rightOut, hru] using hj, path_to_raw w.exitPath, hk, hsum⟩
    have hloop := (syncLoop_raw_iff (t := t) (raw dest) flag).mpr
      ⟨v, sync_to_raw hv hval, allowed_iff.mpr (by simpa [hrv] using hquiet),
        by simpa only [hlv] using w.inputProgress, by simpa only [hlv] using w.outputProgress⟩
    exact ⟨raw dest, rawStates_iff.mpr ⟨w.p.prop, w.q.prop, hval⟩,
      ⟨rfl, w.p.val, w.accepting, rfl⟩, flag, by cases flag <;> simp, hloop, w.r.val,
      w.r.prop, (liveTest_iff _).mpr w.live,
      a, output_letter w.stemPath (List.mem_of_getElem? hia),
      b, output_letter (w.otherStemPath.comp _ w.exitPath) (List.mem_of_getElem? hib), hab, hma⟩

open Cslib.Decidability

private theorem prTake {A B : Type*} [Primcodable A] [Primcodable B] {f : A → List B} {g : A → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).take (g a)) := Primrec.list_take.comp hg hf

private theorem prDrop {A B : Type*} [Primcodable A] [Primcodable B] {f : A → List B} {g : A → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).drop (g a)) := Primrec.list_drop.comp hg hf

private theorem prGet {A B : Type*} [Primcodable A] [Primcodable B] {f : A → List B} {g : A → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a)[g a]?) := Primrec.list_getElem?.comp hf hg

attribute [local fun_prop] prTake prDrop prGet prCond

private def tableEquiv : Table ≃ ℕ × List ℕ × EdgeList ℕ Label where
  toFun t := (t.initial, t.finalStates, t.edges)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem prTable : Primrec tableEquiv := Primrec.of_equiv

private theorem prInitial : Primrec (fun t : Table => t.initial) := Primrec.fst.comp prTable

private theorem prFinal : Primrec (fun t : Table => t.finalStates) :=
  (Primrec.fst.comp Primrec.snd).comp prTable

private theorem prEdges : Primrec (fun t : Table => t.edges) :=
  (Primrec.snd.comp Primrec.snd).comp prTable

attribute [local fun_prop] prInitial prFinal prEdges

private theorem prStateNames : Primrec stateNames := by
  unfold stateNames
  primrec_steps

attribute [local fun_prop] prStateNames

private theorem prAllBuffers : Primrec allBuffers := by
  unfold allBuffers buffers
  primrec_steps

attribute [local fun_prop] prAllBuffers

private theorem prRawStates : Primrec rawStates := by
  unfold rawStates
  primrec_steps

attribute [local fun_prop] prRawStates

set_option maxHeartbeats 450000 in
-- Both choices of tape compare a whole edge and the two residual input words.
private theorem prSyncEdges : Primrec syncEdges := by
  unfold syncEdges enumerateEdges syncTest eqAligned
  primrec_steps

private theorem prReach {X V A : Type*} [Primcodable X] [Primcodable V] [Primcodable A]
    {g : X → EdgeList V A} {a b : X → V} (hg : Primrec g) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => plainReach (g x) (a x) (b x)) := by
  have h : Primrec (fun x => plainEdges (g x)) := by
    unfold plainEdges
    exact Primrec.list_map hg (by unfold Primrec₂; fun_prop)
  exact prReachesZero h ha hb

private theorem prThrough {X V A : Type*} [Primcodable X] [Primcodable V] [Primcodable A]
    {g : X → EdgeList V A} {p : X → V} {f : A → Bool}
    (hg : Primrec g) (hp : Primrec p) (hf : Primrec f) :
    Primrec (fun x => through (g x) (p x) f) := by
  unfold through
  refine Primrec.list_any hg ?_
  unfold Primrec₂
  have he : Primrec (fun z : X × (V × A × V) => z.2) := Primrec.snd
  have hx : Primrec (fun z : X × (V × A × V) => z.1) := Primrec.fst
  have hg' := hg.comp hx
  have hp' := hp.comp hx
  exact prAnd (hf.comp (Primrec.fst.comp (Primrec.snd.comp he)))
    (prAnd (prReach hg' hp' (Primrec.fst.comp he))
      (prReach hg' (Primrec.snd.comp (Primrec.snd.comp he)) hp'))

private theorem prLiveTest : Primrec (fun p : Table × ℕ => liveTest p.1 p.2) := by
  unfold liveTest productive
  apply Primrec.list_any
  · fun_prop
  unfold Primrec₂
  apply prAnd
  · apply prReach <;> fun_prop
  · apply prAnd <;> apply prThrough <;> primrec_steps

private theorem prSyncLoop :
    Primrec (fun p : Table × RawSync × Bool => syncLoop p.1 p.2.1 p.2.2) := by
  have hg : Primrec (fun p : Table × RawSync × Bool =>
      (syncEdges p.1).filter fun e => allowed p.2.2 e.2.1) := by
    unfold allowed
    apply primrec_list_filter
    · primrec_steps
    · exact prSyncEdges.comp Primrec.fst
  unfold syncLoop
  exact prAnd (prThrough hg (by fun_prop) (by primrec_steps))
    (prThrough hg (by fun_prop) (by primrec_steps))

private theorem prMarkTest {X : Type*} [Primcodable X]
    {c n : X → ℕ} {d e : X → Bool} {w : X → List ℕ}
    (hc : Primrec c) (hd : Primrec d) (hn : Primrec n) (he : Primrec e) (hw : Primrec w) :
    Primrec (fun x => markTest (c x) (d x) (n x) (e x) (w x)) :=
  prCond hd (prAnd he (prBEq hn (Primrec.const 0)))
    (prCond he (prBEq (prGet hw hn) (Primrec.option_some.comp hc))
      (prBEq hn (Primrec.list_length.comp hw)))

private theorem prMarkMove {X : Type*} [Primcodable X] {a b n : X → ℕ} {e : X → Move}
    {f h : X → Bool × Bool} (ha : Primrec a) (hb : Primrec b) (he : Primrec e)
    (hf : Primrec f) (hh : Primrec h) (hn : Primrec n) :
    Primrec (fun x => markMove (a x) (b x) (e x) (f x) (h x) (n x)) := by
  have hw := Primrec.snd.comp (Primrec.snd.comp he)
  exact prCond (Primrec.fst.comp he)
    (prAnd (prBEq (Primrec.snd.comp hf) (Primrec.snd.comp hh))
      (prMarkTest ha (Primrec.fst.comp hf) hn (Primrec.fst.comp hh) hw))
    (prAnd (prBEq (Primrec.fst.comp hf) (Primrec.fst.comp hh))
      (prMarkTest hb (Primrec.snd.comp hf) hn (Primrec.snd.comp hh) hw))

private theorem prMarkEdges {X V : Type*} [Primcodable X] [Primcodable V]
    {g : X → EdgeList V Move} {a b : X → ℕ} (hg : Primrec g) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => markEdges (g x) (a x) (b x)) := by
  unfold markEdges
  apply Primrec.list_flatMap hg
  unfold Primrec₂
  apply Primrec.list_flatMap (Primrec.const flags)
  unfold Primrec₂
  apply Primrec.list_flatMap (Primrec.const flags)
  unfold Primrec₂
  apply Primrec.list_map
  · apply primrec_list_filter
    · unfold Primrec₂
      apply prMarkMove <;> fun_prop
    · fun_prop
  · unfold Primrec₂
    fun_prop

private theorem prBridgeEdges {X V W : Type*} [Primcodable X] [Primcodable V] [Primcodable W]
    {g : X → List (ChargedEdge V)} {h : X → List (ChargedEdge W)} {p : X → V} {q : X → W}
    (hg : Primrec g) (hh : Primrec h) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun x => bridgeEdges (g x) (h x) (p x) (q x)) := by
  unfold bridgeEdges
  primrec_steps

private theorem prRightEdges : Primrec rightEdges := by
  unfold rightEdges
  primrec_steps

private theorem prMarkedTestComp {X : Type*} [Primcodable X]
    {t : X → Table} {p : X → RawSync} {f : X → Bool} {r a b : X → ℕ}
    (ht : Primrec t) (hp : Primrec p) (hf : Primrec f) (hr : Primrec r)
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => markedTest (t x) (p x) (f x) (r x) (a x) (b x)) := by
  unfold markedTest
  refine prReachesZero (prBridgeEdges (prMarkEdges (prSyncEdges.comp ht) ha hb)
    (prMarkEdges (prRightEdges.comp ht) ha hb) ?_ ?_) ?_ ?_ <;> fun_prop

private theorem prSyncLoopComp {X : Type*} [Primcodable X]
    {t : X → Table} {p : X → RawSync} {f : X → Bool}
    (ht : Primrec t) (hp : Primrec p) (hf : Primrec f) :
    Primrec (fun x => syncLoop (t x) (p x) (f x)) :=
  prSyncLoop.comp (ht.pair (hp.pair hf))

private theorem prLiveTestComp {X : Type*} [Primcodable X] {t : X → Table} {r : X → ℕ}
    (ht : Primrec t) (hr : Primrec r) : Primrec (fun x => liveTest (t x) (r x)) :=
  prLiveTest.comp (ht.pair hr)

attribute [local fun_prop] prSyncLoopComp prLiveTestComp prMarkedTestComp

private theorem prBadTest : Primrec badTest := by
  unfold badTest outputLetters
  primrec_steps

end PrimitiveRecursive

/-- Combined functionality and continuity decidability (Gire / Prieur): a machine decides from a
finite table whether the transducer is functional and its function is continuous on its domain.

Sources: functionality of a finite Büchi transducer is decidable by F. Gire (restated as Theorem
4.3 in O. Finkel, 2012), and continuity of a functional Büchi transducer on its domain is decidable
by C. Prieur, "How to decide continuity of rational functions on infinite words", *Theoretical
Computer Science* 250(1–2) (2001), 71–82, erratum 276(1–2) (2002), 445–447 (Theorem 4.4 in Finkel,
2012); together these yield the combined decision problem on arbitrary transducer tables. -/
public theorem tm2Decidable_functional_continuous :
    Decidability.TM2Decidable (fun t : BuchiTransducer ℕ ℕ =>
      ∃ h : t.Functional, Continuous (t.value h))
    := by
  apply Decidability.tm2Decidable_iff_computablePred.mpr
  exact Decidability.computablePred_of_primrec_bool (Primrec.not.comp prBadTest) (fun t => by
    rw [show (!badTest t) = true ↔ ¬ badTest t = true by cases badTest t <;> decide,
      badTest_iff, not_bad_iff])

end Cslib.Automata.BuchiTransducer
