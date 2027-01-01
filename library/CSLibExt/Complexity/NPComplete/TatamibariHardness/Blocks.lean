/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Composition

/-!
# Rectangular blocks of Tatamibari tiles

An interface lists one optional signal per tile column. A block has two interpretations.
In a solution one can read its live signals at the first and last rows. Conversely, given
compatible signals, a filling provides the tile witnesses needed to construct a solution.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

/-- A row of contacts. A missing contact carries no signal. -/
abbrev Contacts := List (Option Bool)

/-- A rectangular block of tiles. Its shape function is used only in the given dimensions. -/
structure Block where
  height : ℕ
  width : ℕ
  cell : ℕ → ℕ → Shape

namespace Block

/-- A block laid out with upper left corner at physical row `r`, slot `x`, has all
prescribed gap hits in the given system of separated slots. -/
def Matches (p : Block) (s : Slots) (r x : ℕ) : Prop :=
  ∀ a < p.height, ∀ b < p.width, ∀ y < 18,
    s.Hits (r + 18 * a + y) (x + 26 * b) ((p.cell a b).gaps y)

/-- The live contacts coincide with actual offsets on physical row `r` starting at
slot `x`, with inversion flag `flip` for the lower edge. -/
def Reads (s : Slots) (r x : ℕ) (flip : Bool) (u : Contacts) : Prop :=
  ∀ j, ∀ hj : j < u.length, ∀ b, u[j] = some b →
    s.Signal r (x + 26 * j + 12) (b ^^ flip)

/-- A filling between two lists of contacts. It has matching internal edges, closed
left and right sides and the specified upper and lower contacts at each tile column. -/
structure Fill (p : Block) (u v : Contacts) where
  tile : ℕ → ℕ → Stamp
  shape : ∀ a < p.height, ∀ b < p.width, (tile a b).shape = p.cell a b
  horizontal : ∀ a < p.height, ∀ b, b + 1 < p.width → (tile a b).right = (tile a (b + 1)).left
  vertical : ∀ a, a + 1 < p.height → ∀ b < p.width, (tile a b).bottom = (tile (a + 1) b).top
  west : ∀ a < p.height, 0 < p.width → (tile a 0).left = .closed
  east : ∀ a < p.height, 0 < p.width → (tile a (p.width - 1)).right = .closed
  top : ∀ b < p.width, (tile 0 b).top = u.getD b none
  bottom : ∀ b < p.width, (tile (p.height - 1) b).bottom = v.getD b none

/-- The block has positive height and realizes the relation `R` on full-width contact
lists. Every matching pattern of slots gives related inputs and outputs, and every
related pair has a filling. -/
structure Realizes (p : Block) (R : Contacts → Contacts → Prop) : Prop where
  positive : 0 < p.height
  lengths : ∀ u v, R u v → u.length = p.width ∧ v.length = p.width
  sound : ∀ s r x, p.Matches s r x → ∃ u v, R u v ∧ Reads s r x false u ∧
    Reads s (r + 18 * p.height - 1) x true v
  complete : ∀ u v, R u v → Nonempty (p.Fill u v)

variable {s : Slots} {r x : ℕ} {u v : Contacts} {p q : Block}
  {R S : Contacts → Contacts → Prop}

/-- Contact lists read with inversion on one row and without inversion on the next
agree if their live positions match and both readings start at the same slot. -/
theorem Reads.agree (a : Reads s r x true u) (b : Reads s (r + 1) x false v)
    (h : u.map Option.isSome = v.map Option.isSome) : u = v := by
  have hl : u.length = v.length := by simpa using congrArg List.length h
  apply List.ext_getElem hl
  intro j hj hk
  have hm : u[j].isSome = v[j].isSome := by
    simpa [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk] using
      congrArg (fun l : List Bool => l[j]?) h
  cases hu : u[j] with
  | none =>
    rw [hu] at hm
    cases hv : v[j] <;> simp_all
  | some d =>
    cases hv : v[j] with
    | none => simp [hu, hv] at hm
    | some e =>
      have ha := a j hj d hu
      have hb := b j hk e hv
      simp only [Bool.xor_true, Bool.xor_false] at ha hb
      exact congrArg some (ha.join hb)

/-- Along one physical row, the readings of two consecutive lists concatenate.
The second origin is shifted by 26 slots per column of the first list. -/
theorem Reads.append {flip : Bool} (a : Reads s r x flip u)
    (b : Reads s r (x + 26 * u.length) flip v) : Reads s r x flip (u ++ v) := by
  intro j hj d he
  by_cases h : j < u.length
  · rw [List.getElem_append_left h] at he
    exact a j h _ he
  rw [List.getElem_append_right (by omega)] at he
  rw [List.length_append] at hj
  rw [show x + 26 * j = x + 26 * u.length + 26 * (j - u.length) by omega]
  exact b _ (by omega) _ he

/-- Stack the second block below the first. Vertical composition uses equal widths. -/
def stack (p q : Block) : Block :=
  ⟨p.height + q.height, p.width, fun a b =>
    if a < p.height then p.cell a b else q.cell (a - p.height) b⟩

/-- Place the second block to the right of the first. Horizontal composition uses
equal heights. -/
def beside (p q : Block) : Block :=
  ⟨p.height, p.width + q.width, fun a b =>
    if b < p.width then p.cell a b else q.cell a (b - p.width)⟩

private def Fill.stack {z : Contacts} (f : p.Fill u v) (g : q.Fill v z)
    (hp : 0 < p.height) (hq : 0 < q.height) (e : p.width = q.width) :
    (p.stack q).Fill u z where
  tile a b := if a < p.height then f.tile a b else g.tile (a - p.height) b
  shape := by
    simp only [Block.stack]
    intro a ha b hb
    split
    · exact f.shape _ (by omega) _ hb
    · exact g.shape _ (by omega) _ (by omega)
  horizontal := by
    simp only [Block.stack]
    intro a ha b hb
    split
    · exact f.horizontal _ (by omega) _ hb
    · exact g.horizontal _ (by omega) _ (by omega)
  vertical := by
    simp only [Block.stack]
    intro a ha b hb
    split_ifs with h₁ h₂
    · exact f.vertical _ h₂ _ hb
    · rw [show a + 1 - p.height = 0 by omega, show a = p.height - 1 by omega]
      exact (f.bottom b hb).trans (g.top _ (by omega)).symm
    · omega
    · rw [show a + 1 - p.height = a - p.height + 1 by omega]
      exact g.vertical _ (by omega) _ (by omega)
  west := by
    simp only [Block.stack]
    intro a ha hw
    split
    · exact f.west _ (by omega) hw
    · exact g.west _ (by omega) (by omega)
  east := by
    simp only [Block.stack]
    intro a ha hw
    split
    · exact f.east _ (by omega) hw
    · rw [e]
      exact g.east _ (by omega) (by omega)
  top := by simpa only [Block.stack, ite_eq_left hp] using f.top
  bottom := by
    simp only [Block.stack, ite_eq_right (show ¬p.height + q.height - 1 < p.height by omega),
      show p.height + q.height - 1 - p.height = q.height - 1 by omega, e]
    exact g.bottom

private def Fill.beside {i o : Contacts} (f : p.Fill u v) (g : q.Fill i o)
    (hu : u.length = p.width) (hv : v.length = p.width) (e : p.height = q.height) :
    (p.beside q).Fill (u ++ i) (v ++ o) where
  tile a b := if b < p.width then f.tile a b else g.tile a (b - p.width)
  shape := by
    simp only [Block.beside]
    intro a ha b hb
    split
    · exact f.shape _ ha _ (by omega)
    · exact g.shape _ (by omega) _ (by omega)
  horizontal := by
    simp only [Block.beside]
    intro a ha b hb
    split_ifs with h₁ h₂
    · exact f.horizontal _ ha _ h₂
    · rw [show b + 1 - p.width = 0 by omega, show b = p.width - 1 by omega]
      exact (f.east a ha (by omega)).trans (g.west a (by omega) (by omega)).symm
    · omega
    · rw [show b + 1 - p.width = b - p.width + 1 by omega]
      exact g.horizontal _ (by omega) _ (by omega)
  vertical := by
    simp only [Block.beside]
    intro a ha b hb
    split
    · exact f.vertical _ ha _ (by omega)
    · exact g.vertical _ (by omega) _ (by omega)
  west := by
    simp only [Block.beside, Nat.zero_sub]
    intro a ha hw
    split
    · exact f.west _ ha (by omega)
    · exact g.west _ (by omega) (by omega)
  east := by
    dsimp only [Block.beside]
    intro a ha hw
    change (if p.width + q.width - 1 < p.width then f.tile a (p.width + q.width - 1)
      else g.tile a (p.width + q.width - 1 - p.width)).right = Side.closed
    by_cases h : p.width + q.width - 1 < p.width
    · rw [ite_eq_left h, show p.width + q.width - 1 = p.width - 1 by omega]
      exact f.east _ ha (by omega)
    · rw [ite_eq_right h, show p.width + q.width - 1 - p.width = q.width - 1 by omega]
      exact g.east _ (by omega) (by omega)
  top := by
    simp only [Block.beside, List.getD_eq_getElem?_getD, List.getElem?_append, hu]
    intro b hb
    split
    · exact f.top _ (by omega)
    · exact g.top _ (by omega)
  bottom := by
    simp only [Block.beside, List.getD_eq_getElem?_getD, List.getElem?_append, hv]
    intro b hb
    split
    · exact f.bottom _ (by omega)
    · rw [e]
      exact g.bottom _ (by omega)

/-- Stacking blocks of equal width composes their relations when every output
of the upper block has the same live positions as every input of the lower block. -/
theorem Realizes.stack (hp : p.Realizes R) (hq : q.Realizes S) (hw : p.width = q.width)
    (matchPorts : ∀ u v i o, R u v → S i o → v.map Option.isSome = i.map Option.isSome) :
    (p.stack q).Realizes (fun u o => ∃ v, R u v ∧ S v o) where
  positive := Nat.add_pos_left hp.positive _
  lengths := by
    rintro u o ⟨v, hv, ho⟩
    exact ⟨(hp.lengths u v hv).1, (hq.lengths v o ho).2.trans hw.symm⟩
  sound := by
    intro s r x h
    have top : p.Matches s r x := by
      intro a ha b hb y hy
      simpa [Block.stack, ha] using h a (by dsimp [Block.stack]; omega) b hb y hy
    have bot : q.Matches s (r + 18 * p.height) x := by
      intro a ha b hb y hy
      have hg := h (p.height + a) (by dsimp [Block.stack]; omega) b
        (by dsimp [Block.stack]; omega) y hy
      simpa [Block.stack, Nat.mul_add, Nat.add_assoc] using hg
    obtain ⟨u, v, huv, ru, rv⟩ := hp.sound _ _ _ top
    obtain ⟨i, o, hio, ri, ro⟩ := hq.sound _ _ _ bot
    have := hp.positive
    have eq := rv.agree (v := i) (by rwa [show r + 18 * p.height - 1 + 1 =
      r + 18 * p.height by omega]) (matchPorts u v i o huv hio)
    subst i
    exact ⟨u, o, ⟨v, huv, hio⟩, ru, by
      simpa only [Block.stack, Nat.mul_add, Nat.add_assoc] using ro⟩
  complete := by
    rintro u o ⟨v, huv, hvo⟩
    obtain ⟨f⟩ := hp.complete u v huv
    obtain ⟨g⟩ := hq.complete v o hvo
    exact ⟨f.stack g hp.positive hq.positive hw⟩

/-- Putting blocks of equal height beside each other concatenates both lists of
contacts without introducing a relation between the two blocks. -/
theorem Realizes.beside (hp : p.Realizes R) (hq : q.Realizes S) (he : p.height = q.height) :
    (p.beside q).Realizes (fun a b =>
      ∃ u v i o, R u v ∧ S i o ∧ a = u ++ i ∧ b = v ++ o) where
  positive := hp.positive
  lengths := by
    rintro _ _ ⟨u, v, i, o, huv, hio, rfl, rfl⟩
    obtain ⟨hu, hv⟩ := hp.lengths _ _ huv
    obtain ⟨hi, ho⟩ := hq.lengths _ _ hio
    simp [Block.beside, hu, hv, hi, ho]
  sound := by
    intro s r x h
    have left : p.Matches s r x := by
      intro a ha b hb y hy
      simpa [Block.beside, hb] using h a ha b (by dsimp [Block.beside]; omega) y hy
    have right : q.Matches s r (x + 26 * p.width) := by
      intro a ha b hb y hy
      have hg := h a (by dsimp [Block.beside]; omega) (p.width + b)
        (by dsimp [Block.beside]; omega) y hy
      simpa [Block.beside, Nat.mul_add, Nat.add_assoc] using hg
    obtain ⟨u, v, huv, ru, rv⟩ := hp.sound _ _ _ left
    obtain ⟨i, o, hio, ri, ro⟩ := hq.sound _ _ _ right
    obtain ⟨hu, hv⟩ := hp.lengths _ _ huv
    exact ⟨_, _, ⟨u, v, i, o, huv, hio, rfl, rfl⟩, ru.append (by rwa [hu]),
      rv.append (by rwa [hv, he])⟩
  complete := by
    rintro _ _ ⟨u, v, i, o, huv, hio, rfl, rfl⟩
    obtain ⟨f⟩ := hp.complete u v huv
    obtain ⟨g⟩ := hq.complete i o hio
    obtain ⟨hu, hv⟩ := hp.lengths _ _ huv
    exact ⟨f.beside g hu hv he⟩

/-- Replace a block relation by a pointwise equivalent one. -/
theorem Realizes.congr (hp : p.Realizes R) (e : ∀ u v, R u v ↔ S u v) :
    p.Realizes S := by
  rwa [← show R = S from funext fun u => funext fun v => propext (e u v)]

end Block

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
