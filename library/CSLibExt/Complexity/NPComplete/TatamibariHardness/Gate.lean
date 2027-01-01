/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Programs

/-!
# Two adjacent external lanes

The external lanes have width 64. To pass from contacts 32 and 96 to contacts
12 and 36, divide the 128 columns after the first 34 columns. This permits both
moves in a single tile row. Reverse them at the other end of the program.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- Standard width-64 external contacts for the clause sweeps. -/
def external (v : List Bool) := wires 64 32 v

/-- A row of two independent bars, of widths 34 and 94, with the given local contact
offsets at their inputs and outputs. -/
def adapter (a b c d : ℕ) : Block :=
  (bus 34 (fun j => j == a) (fun j => j == b)).beside
    (bus 94 (fun j => j == c) (fun j => j == d))

private theorem adapter_drives {a c : ℕ} (ha : a < 34) (hc : c < 94) (b d : ℕ) :
    (adapter a b c d).Drives (fun _ : Bool × Bool => True)
      (fun z => atPort 34 a z.1 ++ atPort 94 c z.2)
      (fun z => atPort 34 b z.1 ++ atPort 94 d z.2) := by
  have h := (fanout ha (fun j => j == b)).beside (fanout hc (fun j => j == d)) rfl
  simp only [and_self] at h
  exact h

private theorem enter : (adapter 32 12 62 2).Drives (fun _ : Bool × Bool => True)
    (fun z => external [z.1, z.2]) (fun z => bundle [z.1, z.2]) := by
  apply (adapter_drives (a := 32) (c := 62) (by decide) (by decide) 12 2).congr
  · intros; rfl
  · intros; rfl

private theorem leave : (adapter 12 32 2 62).Drives (fun _ : Bool × Bool => True)
    (fun z => bundle [z.1, z.2]) (fun z => external [z.1, z.2]) := by
  apply (adapter_drives (a := 12) (c := 2) (by decide) (by decide) 32 62).congr
  · intros; rfl
  · intros; rfl

/-- A width-128 gate for two adjacent external lanes, selected by the optional polarity. -/
def gate (p : Option Bool) :=
  ((adapter 32 12 62 2).stack (padded p)).stack (adapter 12 32 2 62)

/-- The gate for `p` exchanges the accumulator and the variable while OR-ing the
variable's agreement with `p` into the accumulator. With no literal it just swaps. -/
theorem gate_drives (p : Option Bool) :
    (gate p).Drives (fun _ : Bool × Bool => True)
      (fun z => external [z.1, z.2]) (fun z => external [z.2, update p z.1 z.2]) := by
  have h := enter.stack (padded_drives p) (padded_size p).1.symm id
    (fun _ _ => trivial) (fun _ _ => rfl)
  exact h.stack leave rfl (fun z => (z.2, update p z.1 z.2))
    (fun _ _ => trivial) (fun _ _ => rfl)

/-- Including both adapters, each two-lane gate has width 128 and height 109. -/
theorem gate_size (p : Option Bool) : (gate p).width = 128 ∧ (gate p).height = 109 := by
  simp only [gate, stack, (padded_size p).2]
  exact ⟨rfl, rfl⟩

/-- Carry `n` external wires straight through one gate height. -/
def straight (n : ℕ) := (lanes 64 32 32 n).copies 108

/-- A straight section realizes the identity on the `n` variable signals. -/
theorem straight_drives (n : ℕ) :
    (straight n).Drives (fun v : List Bool => v.length = n) external external :=
  (lanes_drive (w := 64) (x := 32) (by decide) 32 n).copies 108

/-- A straight section for `n` lanes has the same height as a gate, and width `64*n`. -/
theorem straight_size (n : ℕ) : (straight n).width = 64 * n ∧ (straight n).height = 109 := by
  simp [straight, copies_width, copies_height, lanes_height, lanes_width]

/-- A gate surrounded by `j` untouched lanes on the left and `k` on the right. -/
def stage (j k : ℕ) (p : Option Bool) :=
  ((straight j).beside (gate p)).beside (straight k)

/-- A stage takes one gate height, and contains `j + k + 2` lanes. -/
theorem stage_size (j k : ℕ) (p : Option Bool) :
    (stage j k p).width = 64 * (j + k + 2) ∧ (stage j k p).height = 109 := by
  simp only [stage, beside, (straight_size j).1, (straight_size k).1, (straight_size j).2,
    (gate_size p).1, and_true]
  omega

/-- A stage updates only its two selected lanes. The lists to either side, of
lengths `j` and `k`, pass through unchanged. -/
theorem stage_drives (j k : ℕ) (p : Option Bool) : (stage j k p).Drives
    (fun z : List Bool × Bool × Bool × List Bool => z.1.length = j ∧ z.2.2.2.length = k)
    (fun z => external (z.1 ++ z.2.1 :: z.2.2.1 :: z.2.2.2))
    (fun z => external (z.1 ++ z.2.2.1 :: update p z.2.1 z.2.2.1 :: z.2.2.2)) := by
  have h := (straight_drives j).beside (gate_drives p)
    ((straight_size j).2.trans (gate_size p).2.symm)
  apply (h.beside (straight_drives k) ((straight_size j).2.trans (straight_size k).2.symm)).reindex
    (fun z => ((z.1, (z.2.1, z.2.2.1)), z.2.2.2))
  · exact fun _ hz => ⟨⟨hz.1, trivial⟩, hz.2⟩
  · rintro ⟨⟨u, a, b⟩, v⟩ ⟨⟨hu, _⟩, hv⟩
    exact ⟨(u, a, b, v), ⟨hu, hv⟩, rfl⟩
  · rintro ⟨u, a, b, v⟩ ⟨u', a', b', v'⟩ _ _ h
    simpa [and_assoc] using h
  · intros; simp [external, wires]
  · intros; simp [external, wires]

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
