/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Gate

/-!
# Sweeping one clause

A forward pass moves the accumulator rightward and updates it with each literal.
A return pass of plain swaps moves it back to the left, restoring every variable.
Between them is one straight stage, also covering the case of no remaining variables.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- Given optional polarities indexed from zero, fold the variables starting at index
`j` into a Boolean accumulator. -/
def accumulate (p : ℕ → Option Bool) (j : ℕ) (a : Bool) : List Bool → Bool
  | [] => a
  | b :: v => accumulate p (j + 1) (update (p j) a b) v

/-- A sweep over `k` remaining variables, with `j` earlier variables to the left. -/
def sweep (p : ℕ → Option Bool) (j : ℕ) : ℕ → Block
  | 0 => straight (j + 1)
  | k + 1 => (stage j k (p j)).stack ((sweep p (j + 1) k).stack (stage j k none))

/-- The sweep uses one lane per variable plus one for the accumulator, and two
stages per remaining variable plus one straight stage. -/
theorem sweep_size (p : ℕ → Option Bool) (j k : ℕ) :
    (sweep p j k).width = 64 * (j + k + 1) ∧ (sweep p j k).height = 109 * (2 * k + 1) := by
  induction k generalizing j with
  | zero => exact straight_size (j + 1)
  | succ k ih =>
    simp only [sweep, stack, (stage_size j k (p j)).1, (stage_size j k (p j)).2,
      (stage_size j k none).2, (ih (j + 1)).2]
    omega

private def fronts (j k : ℕ) (z : List Bool × Bool × List Bool) :=
  z.1.length = j ∧ z.2.2.length = k

private def before (z : List Bool × Bool × List Bool) :=
  external (z.1 ++ z.2.1 :: z.2.2)

private def after (p : ℕ → Option Bool) (j : ℕ) (z : List Bool × Bool × List Bool) :=
  external (z.1 ++ accumulate p j z.2.1 z.2.2 :: z.2.2)

private theorem empty_sweep (p : ℕ → Option Bool) (j : ℕ) :
    (sweep p j 0).Drives (fronts j 0) before (after p j) := by
  apply (straight_drives (j + 1)).reindex (fun z => z.1 ++ z.2.1 :: z.2.2)
  · rintro ⟨u, a, v⟩ ⟨hu, hv⟩
    simp [hu, hv]
  · intro v hv
    have he : (v.drop j).length = 1 := by simp [hv]
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp he
    refine ⟨(v.take j, a, []), ⟨by simp [hv], rfl⟩, ?_⟩
    simpa only [ha] using List.take_append_drop j v
  · rintro ⟨u, a, v⟩ ⟨w, b, t⟩ ⟨hu, _⟩ ⟨hw, _⟩ he
    obtain ⟨rfl, eq⟩ := List.append_inj he (hu.trans hw.symm)
    simp only [List.cons.injEq] at eq
    exact Prod.ext rfl (Prod.ext eq.1 eq.2)
  · intros; rfl
  · rintro ⟨u, a, v⟩ ⟨_, hv⟩
    dsimp only at hv
    simp [List.length_eq_zero_iff.mp hv, after, accumulate]

private theorem sweep_induction (p : ℕ → Option Bool) (j k : ℕ) :
    (sweep p j k).Drives (fronts j k) before (after p j) := by
  induction k generalizing j with
  | zero => exact empty_sweep p j
  | succ k ih =>
    have width := (sweep_size p (j + 1) k).1
    have h₁ := (stage_size j k (p j)).1
    have h₂ := (stage_size j k none).1
    have back := (ih (j + 1)).stack (stage_drives j k none) (by omega)
      (fun z => (z.1.take j, (z.1.drop j).headD false,
        accumulate p (j + 1) z.2.1 z.2.2, z.2.2))
      (by rintro ⟨u, a, v⟩ ⟨hu, hv⟩; simp [hu, hv])
      (by
        rintro ⟨u, a, v⟩ ⟨hu, _⟩
        have hd : (u.drop j).length = 1 := by simp [hu]
        obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hd
        have eq := List.take_append_drop j u
        rw [hb] at eq
        simp only [after, hb, List.headD_cons]
        simpa only [List.append_assoc, List.singleton_append] using
          congrArg (fun l => external (l ++ accumulate p (j + 1) a v :: v)) eq.symm)
    have hw : (stage j k (p j)).width =
        ((sweep p (j + 1) k).stack (stage j k none)).width := by
      simp only [stack, h₁, width, Nat.add_right_comm j 1 k]
    have front := (stage_drives j k (p j)).stack back
      hw
      (fun z => (z.1 ++ [z.2.2.1], update (p j) z.2.1 z.2.2.1, z.2.2.2))
      (by rintro ⟨u, a, b, v⟩ ⟨hu, hv⟩; simp [fronts, hu, hv])
      (by intros; simp [before])
    rw [sweep]
    apply front.reindex
      (fun z => (z.1, z.2.1, z.2.2.headD false, z.2.2.tail))
    · rintro ⟨u, a, v⟩ ⟨hu, hv⟩
      simp [hu, hv]
    · rintro ⟨u, a, b, v⟩ ⟨hu, hv⟩
      exact ⟨(u, a, b :: v), ⟨hu, by simp [hv]⟩, rfl⟩
    · rintro ⟨u, a, _ | ⟨b, v⟩⟩ ⟨w, c, _ | ⟨d, t⟩⟩ <;> simp [fronts]
    · rintro ⟨u, a, _ | ⟨b, v⟩⟩ <;> simp [fronts, before]
    · rintro ⟨u, a, _ | ⟨b, v⟩⟩ ⟨hu, hv⟩
      · simp at hv
      · dsimp only [after, List.headD_cons, List.tail_cons, accumulate]
        rw [← hu, List.take_left, List.drop_left]
        simp [hu, update]

/-- A full sweep over `n` variables preserves their order and replaces the initial
bit by the result of accumulating the signed literals. -/
theorem sweep_drives (p : ℕ → Option Bool) (n : ℕ) :
    (sweep p 0 n).Drives (fun z : Bool × List Bool => z.2.length = n)
      (fun z => external (z.1 :: z.2))
      (fun z => external (accumulate p 0 z.1 z.2 :: z.2)) := by
  apply (sweep_induction p 0 n).reindex (fun z => ([], z))
  · exact fun _ h => ⟨rfl, h⟩
  · rintro ⟨u, a, v⟩ ⟨hu, hv⟩
    have : u = [] := List.length_eq_zero_iff.mp hu
    exact ⟨(a, v), hv, by rw [this]⟩
  · simp
  · intros; rfl
  · intros; rfl

/-- The accumulator is true precisely when it starts true or the list contains
a bit matching the polarity at its absolute index. -/
theorem accumulate_iff (p : ℕ → Option Bool) (j : ℕ) (a : Bool) (v : List Bool) :
    accumulate p j a v = true ↔ a = true ∨ ∃ k b, v[k]? = some b ∧ p (j + k) = some b := by
  induction v generalizing j a with
  | nil => simp [accumulate]
  | cons b v ih =>
    rw [accumulate, ih]
    simp only [update, Bool.or_eq_true, beq_iff_eq, or_assoc]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro (e | ⟨k, b, hv, hp⟩)
      · exact ⟨0, b, rfl, e⟩
      exact ⟨k + 1, b, by simpa using hv, by rwa [show j + (k + 1) = j + 1 + k by omega]⟩
    · rintro ⟨_ | k, c, hc, he⟩
      · have : b = c := Option.some.inj hc
        exact Or.inl (this.symm ▸ he)
      exact Or.inr ⟨k, c, by simpa using hc, by rwa [show j + 1 + k = j + (k + 1) by omega]⟩

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
