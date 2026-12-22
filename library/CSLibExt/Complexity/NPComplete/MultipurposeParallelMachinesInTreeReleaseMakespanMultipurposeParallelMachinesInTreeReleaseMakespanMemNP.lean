/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespanDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Perm.Subperm
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Multipurpose parallel machine scheduling belongs to NP

* `multipurposeParallelMachinesInTreeReleaseMakespan_mem_NP` gives polynomial-time
  verification with a polynomially bounded certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan

open PrecedenceConstrainedScheduling (Task taskLength Prec)
open ParallelMachinesInTreeReleaseMakespan (releaseDate)

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Instance := MultipurposeParallelMachinesInTreeReleaseMakespanInstance
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Certificate := ℕ × List Row

private theorem decNat {b : Bits} {n : ℕ} (h : bitDecode b = some n) :
    decodeNat b = n :=
  Option.some.inj h

private theorem decodePack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p q : Bits} {a : α} {b : β} (ha : bitDecode p = some a) (hb : bitDecode q = some b) :
    bitDecode (delimit p ++ q) = some (a, b) := by
  change (match undelimit (delimit p ++ q) with
    | none => none
    | some (x, y) => match bitDecode (α := α) x, bitDecode (α := β) y with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  simp [ha, hb]

/-- A polynomial-time field access together with its meaning on decoded inputs. -/
private structure Field (α β : Type) [BitstringEncoding α] [BitstringEncoding β] where
  value : α → β
  raw : Bits → Bits
  poly : IsPolyTime raw
  correct : ∀ {x a}, bitDecode x = some a → bitDecode (raw x) = some (value a)

/-- A Boolean test on raw bits and the property it decides on decoded inputs. -/
private structure Check (α : Type) [BitstringEncoding α] where
  holds : α → Prop
  raw : Bits → Bool
  poly : IsPolyTime raw
  correct : ∀ {x a}, bitDecode x = some a → (raw x = true ↔ holds a)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem polyIdentity : IsPolyTime (id : Bits → Bits) := by
  have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  convert h using 1
  funext xs
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [scan, ← ih]

private def Field.self : Field α α :=
  ⟨id, id, polyIdentity, fun h => h⟩

private def Field.left (f : Field α (β × γ)) : Field α β :=
  ⟨fun a => (f.value a).1, fun x => firstFrame (f.raw x), f.poly.comp polyFirstFrame,
    fun h => (decode_pair_fields (f.correct h)).1⟩

private def Field.right (f : Field α (β × γ)) : Field α γ :=
  ⟨fun a => (f.value a).2, fun x => afterFrame (f.raw x), f.poly.comp polyAfterFrame,
    fun h => (decode_pair_fields (f.correct h)).2⟩

private def Field.const (b : β) : Field α β :=
  ⟨fun _ => b, fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode b⟩

private def Field.pair (f : Field α β) (g : Field α γ) : Field α (β × γ) :=
  ⟨fun a => (f.value a, g.value a), fun x => delimit (f.raw x) ++ g.raw x,
    polyPack f.poly g.poly, fun h => decodePack (f.correct h) (g.correct h)⟩

private def Field.get (l : Field α (List β)) (j : Field α ℕ) (d : β) : Field α β where
  value a := (l.value a).getD (j.value a) d
  raw x := if frameLt (j.raw x) (l.raw x) then frameAt (j.raw x) (l.raw x) else bitEncode d
  poly := polyIte (polyFrameLt j.poly l.poly) (polyFrameAt j.poly l.poly) (polyConst _)
  correct := by
    intro x a h
    have hj := decNat (j.correct h)
    have hl := l.correct h
    rw [frameLt_decode hl, hj]
    by_cases hb : j.value a < (l.value a).length
    · simp only [hb, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hb]
      simpa only [hj] using frameAt_decode hl (j := j.raw x) (by rwa [hj])
    · simp [hb, List.getD]

private def Check.and (p q : Check α) : Check α where
  holds a := p.holds a ∧ q.holds a
  raw x := p.raw x && q.raw x
  poly := IsPolyTime.combine Bool.and p.poly q.poly
  correct h := by simp only [Bool.and_eq_true, p.correct h, q.correct h]

private def Check.not (p : Check α) : Check α where
  holds a := ¬ p.holds a
  raw x := !p.raw x
  poly := polyNotB p.poly
  correct := by
    intro x a h
    have hp := p.correct h
    cases e : p.raw x <;> simp_all

private def Check.implies (p q : Check α) : Check α where
  holds a := p.holds a → q.holds a
  raw x := !p.raw x || q.raw x
  poly := IsPolyTime.combine Bool.or (polyNotB p.poly) q.poly
  correct := by
    intro x a h
    have hp := p.correct h
    have hq := q.correct h
    cases e : p.raw x <;> cases f : q.raw x <;> simp_all

private def Check.eq (f g : Field α ℕ) : Check α where
  holds a := f.value a = g.value a
  raw x := decide (decodeNat (f.raw x) = decodeNat (g.raw x))
  poly := polyNatEq f.poly g.poly
  correct h := by simp only [decide_eq_true_eq, decNat (f.correct h), decNat (g.correct h)]

private def Check.lt (f g : Field α ℕ) : Check α where
  holds a := f.value a < g.value a
  raw x := decide (decodeNat (f.raw x) < decodeNat (g.raw x))
  poly := polyNatLt f.poly g.poly
  correct h := by simp only [decide_eq_true_eq, decNat (f.correct h), decNat (g.correct h)]

private def Check.count (l : Field α (List β)) (n : Field α ℕ) : Check α where
  holds a := (l.value a).length = n.value a
  raw x := frameCountEq (n.raw x) (l.raw x)
  poly := polyFrameCountEq n.poly l.poly
  correct h := by rw [frameCountEq_decode (l.correct h), decNat (n.correct h), decide_eq_true_eq]

private def Check.all (l : Field α (List β)) (p : Check (α × β)) : Check α where
  holds a := ∀ b ∈ l.value a, p.holds (a, b)
  raw x := allF (fun c b => p.raw (delimit c ++ b)) x (l.raw x)
  poly := polyAllF (by simpa only [Function.comp_def] using
    (polyPack polyFirstFrame polyAfterFrame).comp p.poly)
    (polyIdentity) l.poly
  correct := by
    classical
    intro x a hx
    rw [allF_decode (l.correct hx) (Q := fun b => decide (p.holds (a, b)))]
    · simp only [List.all_eq_true, decide_eq_true_eq]
    · intro b v hb
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact p.correct (decodePack hx hb)

private def Check.any (l : Field α (List β)) (p : Check (α × β)) : Check α where
  holds a := ∃ b ∈ l.value a, p.holds (a, b)
  raw x := anyF (fun c b => p.raw (delimit c ++ b)) x (l.raw x)
  poly := polyAnyF (by simpa only [Function.comp_def] using
    (polyPack polyFirstFrame polyAfterFrame).comp p.poly)
    (polyIdentity) l.poly
  correct := by
    classical
    intro x a hx
    rw [anyF_decode (l.correct hx) (Q := fun b => decide (p.holds (a, b)))]
    · simp only [List.any_eq_true, decide_eq_true_eq]
    · intro b v hb
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact p.correct (decodePack hx hb)

private def Field.comp {δ : Type} [BitstringEncoding δ] (g : Field β δ)
    (f : Field α β) : Field α δ :=
  ⟨g.value ∘ f.value, g.raw ∘ f.raw, f.poly.comp g.poly, fun h => g.correct (f.correct h)⟩

private def Field.onLeft (f : Field α β) : Field (α × γ) β :=
  f.comp Field.self.left

private def Check.memNat (n : Field α ℕ) (l : Field α (List ℕ)) : Check α :=
  let p := Check.any l (Check.eq Field.self.right n.onLeft)
  { p with
    holds := fun a => n.value a ∈ l.value a
    correct := fun h => (p.correct h).trans (by
      change (∃ b ∈ l.value _, b = n.value _) ↔ _
      constructor
      · rintro ⟨b, hb, e⟩
        exact e ▸ hb
      · intro hb
        exact ⟨_, hb, rfl⟩) }

private def Check.edge (e : Field α (List (ℕ × ℕ))) (u v : Field α ℕ) : Check α :=
  let p := Check.any e
    ((Check.eq Field.self.right.left u.onLeft).and (Check.eq Field.self.right.right v.onLeft))
  { p with
    holds := fun a => (u.value a, v.value a) ∈ e.value a
    correct := fun h => (p.correct h).trans (by
      change (∃ b ∈ e.value _, b.1 = u.value _ ∧ b.2 = v.value _) ↔ _
      constructor
      · rintro ⟨⟨j, k⟩, hjk, hj, hk⟩
        convert hjk using 2
        · exact hj.symm
        · exact hk.symm
      · intro hmem
        exact ⟨_, hmem, rfl, rfl⟩) }

private theorem decodeAppend {xs ys : Bits} {as bs : List β}
    (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs) :
    bitDecode (xs ++ ys) = some (as ++ bs) := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = _ at hx
  change (undelimitBlocks ys).bind (List.mapM bitDecode) = _ at hy
  obtain ⟨xp, hxp, hxa⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨yp, hyp, hya⟩ := Option.bind_eq_some_iff.mp hy
  rw [blocks_decode_sound hxp, blocks_decode_sound hyp, ← List.flatten_append, ← List.map_append]
  change (undelimitBlocks ((List.map delimit (xp ++ yp)).flatten)).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  change List.mapM bitDecode (xp ++ yp) = _
  rw [List.mapM_append, hxa, hya]
  rfl

private def Field.appendList (f g : Field α (List β)) : Field α (List β) :=
  ⟨fun a => f.value a ++ g.value a, fun x => f.raw x ++ g.raw x,
    polyAppend f.poly g.poly, fun h => decodeAppend (f.correct h) (g.correct h)⟩

private def Field.singletonList (f : Field α β) : Field α (List β) :=
  ⟨fun a => [f.value a], fun x => delimit (f.raw x),
    f.poly.comp polyDelimit, fun h => by
      rw [← List.append_nil (delimit _), decode_list_delimit, f.correct h]
      rfl⟩

private def Check.zip (f : Field α (List β)) (g : Field α (List γ))
    (p : Check (α × β × γ)) : Check α where
  holds a := (f.value a).length = (g.value a).length ∧
    ∀ b ∈ (f.value a).zip (g.value a), p.holds (a, b)
  raw x := all2 (fun c b d => p.raw (delimit c ++ (delimit b ++ d))) x (f.raw x) (g.raw x)
  poly := polyAll2 (by simpa only [Function.comp_def] using
    (polyPack polyFirstFrame
      (polyPack (polyAfterFrame.comp polyFirstFrame)
        (polyAfterFrame.comp polyAfterFrame))).comp p.poly) (polyIdentity) f.poly g.poly
  correct := by
    classical
    intro x a hx
    rw [all2_decode (f.correct hx) (g.correct hx)
      (Q := fun b d => decide (p.holds (a, b, d)))]
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    · intro b d u v hb hd
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact p.correct (decodePack hx (decodePack hb hd))

private abbrev Context := Instance × Certificate

private def inst : Field Context Instance := Field.self.left
private def jobLengths : Field Context (List ℕ) := inst.left.left.left
private def machines : Field Context ℕ := inst.left.left.right.left
private def edges : Field Context (List (ℕ × ℕ)) := inst.left.left.right.right.left
private def deadline : Field Context ℕ := inst.left.left.right.right.right
private def releases : Field Context (List ℕ) := inst.left.right
private def eligibility : Field Context (List (List ℕ)) := inst.right
private def count : Field Context ℕ := Field.self.right.left
private def rows : Field Context (List Row) := Field.self.right.right

private def ordered : Check Context :=
  let sentinel := (count.pair (Field.const (0, 0))).singletonList
  let a : Field (Context × Row × Row) ℕ := Field.self.right.left.left
  let b : Field (Context × Row × Row) ℕ := Field.self.right.right.left
  let n : Field (Context × Row × Row) ℕ := count.onLeft
  Check.zip (sentinel.appendList rows) (rows.appendList sentinel)
    (((Check.lt a n).and (Check.lt b n)).implies (Check.lt a b))

private def counts : Check Context :=
  (Check.count jobLengths count).and <|
    (Check.count releases count).and <|
    (Check.count eligibility count).and <| Check.count rows count

private def dataValid : Check Context :=
  (Check.all jobLengths (Check.eq Field.self.right (Field.const 1))).and <|
    (Check.lt (Field.const 0) machines).and <| (Check.lt (Field.const 0) deadline).and <|
    (Check.all edges ((Check.lt Field.self.right.left count.onLeft).and
      (Check.lt Field.self.right.right count.onLeft))).and <|
    Check.all eligibility ((Check.any Field.self.right
      (Check.lt (Field.const 0) (Field.const 1))).and
      (Check.all Field.self.right (Check.lt Field.self.right machines.onLeft.onLeft)))

private def orderValid : Check Context :=
  (Check.all rows (Check.not (Check.edge edges.onLeft Field.self.right.left
    Field.self.right.left))).and <|
  Check.all rows <| Check.all rows.onLeft <| Check.all rows.onLeft.onLeft <|
    let e := edges.onLeft.onLeft.onLeft
    let a := Field.self.left.left.right.left
    let b := Field.self.left.right.left
    let c := Field.self.right.left
    ((Check.edge e a b).and (Check.edge e b c)).implies (Check.edge e a c)

private def immediate (c : Field α Context) (a b : Field α ℕ) : Check α :=
  (Check.edge (edges.comp c) a b).and <| Check.not <|
    Check.any (rows.comp c) <|
      (Check.edge (edges.comp c).onLeft a.onLeft Field.self.right.left).and
        (Check.edge (edges.comp c).onLeft Field.self.right.left b.onLeft)

private def forestValid : Check Context :=
  Check.all rows <| Check.all rows.onLeft <| Check.all rows.onLeft.onLeft <|
    let c := Field.self.left.left.left
    let t := Field.self.left.left.right.left
    let a := Field.self.left.right.left
    let b := Field.self.right.left
    ((immediate c t a).and (immediate c t b)).implies (Check.eq a b)

private def rowValid : Check Context :=
  Check.all rows <|
    let j := Field.self.right.left
    let s := Field.self.right.right.left
    let m := Field.self.right.right.right
    (Check.lt j count.onLeft).and <|
      (Check.memNat m (eligibility.onLeft.get j [])).and <|
      (Check.not (Check.lt s (releases.onLeft.get j 0))).and <| Check.lt s deadline.onLeft

private def pairValid : Check Context :=
  Check.all rows <| Check.all rows.onLeft <|
    let a := Field.self.left.right
    let b := Field.self.right
    (((Check.not (Check.eq a.left b.left)).and (Check.eq a.right.right b.right.right)).implies
      (Check.not (Check.eq a.right.left b.right.left))).and <|
    ((Check.edge edges.onLeft.onLeft a.left b.left).implies (Check.lt a.right.left b.right.left))

private def verifierCheck : Check Context :=
  counts.and <| ordered.and <| dataValid.and <| orderValid.and <|
    forestValid.and <| rowValid.and pairValid

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    verifierCheck.raw (delimit q.1 ++ q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have he := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_prod
      (polyDecodable_prod hl (polyDecodable_prod hn (polyDecodable_prod he hn))) hl)
      (polyDecodable_list hl)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod hn (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn)))
  refine polyFromRaw ((IsPolyTime.combine Bool.and (hi _ hX) (hc _ hW)).combine Bool.and
    ((polyPack hX hW).comp verifierCheck.poly)) ?_
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem verify_some {x w : Bits} {i : Instance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ verifierCheck.holds (i, c) := by
  simpa only [verify, hx, hw, Option.isSome_some, Bool.true_and] using
    verifierCheck.correct (decodePack hx hw)

private theorem adjacent_iff {i : Instance} (n : ℕ) (rs : List Row)
    (hr : ∀ r ∈ rs, r.1 < n) :
    ordered.holds (i, n, rs) ↔ rs.Pairwise (fun a b => a.1 < b.1) := by
  let z : Row := (n, 0, 0)
  let ok : Row × Row → Prop := fun p => p.1.1 < n ∧ p.2.1 < n → p.1.1 < p.2.1
  have hz : ∀ a, ok (a, z) ∧ ok (z, a) := by
    intro a
    simp [ok, z]
  have step (a : Row) (l : List Row) (ha : a.1 < n) (hl : ∀ b ∈ l, b.1 < n) :
      (∀ p ∈ (a :: l).zip (l ++ [z]), ok p) ↔
        (a :: l).Pairwise (fun a b => a.1 < b.1) := by
    induction l generalizing a with
    | nil => simp [(hz a).1]
    | cons b l ih =>
      have hb := hl b (by simp)
      have ht : ∀ c ∈ l, c.1 < n := fun c hc => hl c (by simp [hc])
      rw [List.cons_append, List.zip_cons_cons, List.forall_mem_cons, ih b hb ht]
      change (ok (a, b) ∧ _) ↔ _
      rw [show ok (a, b) ↔ a.1 < b.1 from ⟨fun h => h ⟨ha, hb⟩, fun h _ => h⟩]
      constructor
      · rintro ⟨hab, hp⟩
        refine List.pairwise_cons.mpr ⟨?_, hp⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hab
        · exact hab.trans ((List.pairwise_cons.mp hp).1 c hc)
      · intro hp
        obtain ⟨ha', hpair⟩ := List.pairwise_cons.mp hp
        exact ⟨ha' b (by simp), hpair⟩
  change ([z] ++ rs).length = (rs ++ [z]).length ∧
    (∀ p ∈ (z :: rs).zip (rs ++ [z]), ok p) ↔ _
  simp only [List.length_append, List.length_singleton, Nat.add_comm 1 rs.length,
    eq_self, true_and]
  cases rs with
  | nil => simp [(hz z).1]
  | cons a rs =>
    rw [List.cons_append, List.zip_cons_cons, List.forall_mem_cons]
    exact ⟨fun h => (step a rs (hr a (by simp)) (fun b hb => hr b (by simp [hb]))).mp h.2,
      fun h => ⟨(hz a).2,
        (step a rs (hr a (by simp)) (fun b hb => hr b (by simp [hb]))).mpr h⟩⟩

private theorem covers {n : ℕ} {rs : List Row} (hn : rs.length = n)
    (hb : ∀ r ∈ rs, r.1 < n) (hs : rs.Pairwise (fun a b => a.1 < b.1)) :
    ∀ j : Fin n, ∃ r ∈ rs, r.1 = j.val := by
  let indices := rs.map Prod.fst
  have hd : indices.Nodup := by
    change List.Pairwise (· ≠ ·) (rs.map Prod.fst)
    rw [List.pairwise_map]
    exact hs.imp fun h => Nat.ne_of_lt h
  have hsub : indices ⊆ List.range n := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (hb r hr)
  have hp := (hd.subperm hsub).perm_of_length_le (by simp [indices, hn])
  intro j
  exact List.mem_map.mp (hp.symm.subset (List.mem_range.mpr j.isLt))

private theorem forallRows {n : ℕ} {rs : List Row} (hb : ∀ r ∈ rs, r.1 < n)
    (hc : ∀ j : Fin n, ∃ r ∈ rs, r.1 = j.val) {P : ℕ → Prop} :
    (∀ r ∈ rs, P r.1) ↔ ∀ j : Fin n, P j.val := by
  constructor
  · intro h j
    obtain ⟨r, hr, e⟩ := hc j
    exact e ▸ h r hr
  · exact fun h r hr => h ⟨r.1, hb r hr⟩

private theorem forallThreeRows {n : ℕ} {rs : List Row} (hb : ∀ r ∈ rs, r.1 < n)
    (hc : ∀ j : Fin n, ∃ r ∈ rs, r.1 = j.val) (P : ℕ → ℕ → ℕ → Prop) :
    (∀ a ∈ rs, ∀ b ∈ rs, ∀ c ∈ rs, P a.1 b.1 c.1) ↔
      ∀ a b c : Fin n, P a.val b.val c.val := by
  constructor
  · intro h a b c
    obtain ⟨ra, ha, ea⟩ := hc a
    obtain ⟨rb, hb', eb⟩ := hc b
    obtain ⟨rc, hc', ec⟩ := hc c
    simpa only [ea, eb, ec] using h ra ha rb hb' rc hc'
  · exact fun h a ha b hb' c hc' => h ⟨a.1, hb a ha⟩ ⟨b.1, hb b hb'⟩ ⟨c.1, hb c hc'⟩

private theorem taskLength_one {i : Instance}
    (h : ∀ l ∈ i.1.1.1, l = 1) (t : Task i.1.1) : taskLength i.1.1 t = 1 :=
  h _ (List.get_mem _ _)

private theorem order_spec {n : ℕ} (i : Instance) (rs : List Row)
    (hb : ∀ r ∈ rs, r.1 < i.1.1.1.length)
    (hc : ∀ j : Task i.1.1, ∃ r ∈ rs, r.1 = j.val) :
    orderValid.holds (i, n, rs) ↔ IsStrictOrder (Task i.1.1) (Prec i.1.1) := by
  let e := i.1.1.2.2.1
  change ((∀ a ∈ rs, (a.1, a.1) ∉ e) ∧
    (∀ a ∈ rs, ∀ b ∈ rs, ∀ c ∈ rs,
      (a.1, b.1) ∈ e ∧ (b.1, c.1) ∈ e → (a.1, c.1) ∈ e)) ↔ _
  rw [forallRows hb hc (P := fun a => (a, a) ∉ e),
    forallThreeRows hb hc (fun a b c => (a, b) ∈ e ∧ (b, c) ∈ e → (a, c) ∈ e)]
  constructor
  · rintro ⟨hirr, htrans⟩
    exact { irrefl := hirr, trans := fun _ _ _ h₁ h₂ => htrans _ _ _ ⟨h₁, h₂⟩ }
  · intro h
    exact ⟨h.irrefl, fun a b c h' => h.trans a b c h'.1 h'.2⟩

private theorem forest_spec {n : ℕ} (i : Instance) (rs : List Row)
    (hb : ∀ r ∈ rs, r.1 < i.1.1.1.length)
    (hc : ∀ j : Task i.1.1, ∃ r ∈ rs, r.1 = j.val) :
    forestValid.holds (i, n, rs) ↔
      ∀ t a b, PrecedenceConstrainedSchedulingOpposingForests.ImmediatePredecessor i.1.1 t a →
        PrecedenceConstrainedSchedulingOpposingForests.ImmediatePredecessor i.1.1 t b → a = b := by
  let e := i.1.1.2.2.1
  let immediateOnRows (a b : ℕ) := (a, b) ∈ e ∧
    ¬ ∃ c ∈ rs, (a, c.1) ∈ e ∧ (c.1, b) ∈ e
  have him (a b : Task i.1.1) : immediateOnRows a b ↔
      PrecedenceConstrainedSchedulingOpposingForests.ImmediatePredecessor i.1.1 a b := by
    change ((a.val, b.val) ∈ e ∧ ¬ ∃ c ∈ rs, (a.val, c.1) ∈ e ∧ (c.1, b.val) ∈ e) ↔ _
    simp only [not_exists, not_and]
    rw [forallRows hb hc (P := fun c => (a.val, c) ∈ e → (c, b.val) ∉ e)]
    simp only [PrecedenceConstrainedSchedulingOpposingForests.ImmediatePredecessor,
      Prec, not_and, e]
  change (∀ t ∈ rs, ∀ a ∈ rs, ∀ b ∈ rs,
    immediateOnRows t.1 a.1 ∧ immediateOnRows t.1 b.1 → a.1 = b.1) ↔ _
  rw [forallThreeRows hb hc (fun t a b =>
    immediateOnRows t a ∧ immediateOnRows t b → a = b)]
  simp only [him, Fin.val_inj, and_imp]

private theorem data_spec {n : ℕ} (i : Instance) (rs : List Row) :
    dataValid.holds (i, n, rs) ↔
      (∀ l ∈ i.1.1.1, l = 1) ∧ 0 < i.1.1.2.1 ∧ 0 < i.1.1.2.2.2 ∧
      (∀ p ∈ i.1.1.2.2.1, p.1 < n ∧ p.2 < n) ∧
      (∀ μ ∈ i.2, μ ≠ [] ∧ ∀ k ∈ μ, k < i.1.1.2.1) := by
  change (_ ∧ _ ∧ _ ∧ _ ∧ ∀ μ ∈ i.2,
    (∃ b ∈ μ, (0 : ℕ) < 1) ∧ ∀ k ∈ μ, k < i.1.1.2.1) ↔ _
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨h₁, h₂, h₃, h₄, fun μ hμ => ?_⟩
    obtain ⟨⟨k, hk, _⟩, hb⟩ := h₅ μ hμ
    exact ⟨fun e => by simp [e] at hk, hb⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨h₁, h₂, h₃, h₄, fun μ hμ => ?_⟩
    obtain ⟨hne, hb⟩ := h₅ μ hμ
    cases μ with
    | nil => exact (hne rfl).elim
    | cons k ks => exact ⟨⟨k, by simp, by decide⟩, hb⟩

private theorem row_spec (i : Instance) (n : ℕ) (rs : List Row) :
    rowValid.holds (i, n, rs) ↔
      ∀ r ∈ rs, r.1 < n ∧ r.2.2 ∈ i.2.getD r.1 [] ∧
        i.1.2.getD r.1 0 ≤ r.2.1 ∧ r.2.1 < i.1.1.2.2.2 := by
  change (∀ r ∈ rs, r.1 < n ∧ r.2.2 ∈ i.2.getD r.1 [] ∧
    ¬ r.2.1 < i.1.2.getD r.1 0 ∧ r.2.1 < i.1.1.2.2.2) ↔ _
  simp only [not_lt]

private theorem pair_spec (i : Instance) (n : ℕ) (rs : List Row) :
    pairValid.holds (i, n, rs) ↔
      ∀ a ∈ rs, ∀ b ∈ rs,
        (a.1 ≠ b.1 → a.2.2 = b.2.2 → a.2.1 ≠ b.2.1) ∧
        ((a.1, b.1) ∈ i.1.1.2.2.1 → a.2.1 < b.2.1) := by
  change (∀ a ∈ rs, ∀ b ∈ rs,
    (a.1 ≠ b.1 ∧ a.2.2 = b.2.2 → a.2.1 ≠ b.2.1) ∧
    ((a.1, b.1) ∈ i.1.1.2.2.1 → a.2.1 < b.2.1)) ↔ _
  simp only [and_imp]

private theorem check_sound (i : Instance) (n : ℕ) (rs : List Row)
    (h : verifierCheck.holds (i, n, rs)) :
    WellFormed i ∧ MultipurposeParallelMachinesInTreeReleaseMakespanFeasible i := by
  classical
  obtain ⟨⟨hn, hrel, helig, hlen⟩, hsorted, hd, ho, hf, hr, hp⟩ := h
  change i.1.1.1.length = n at hn
  subst n
  obtain ⟨hunit, hm, hK, hedges, hμ⟩ := (data_spec i rs).mp hd
  have hv := (row_spec i _ rs).mp hr
  have hbound : ∀ r ∈ rs, r.1 < i.1.1.1.length := fun r hr => (hv r hr).1
  have hcover := covers hlen hbound ((adjacent_iff _ _ hbound).mp hsorted)
  refine ⟨⟨⟨⟨hunit, hm, hedges, (order_spec i rs hbound hcover).mp ho, hK⟩,
    hrel, (forest_spec i rs hbound hcover).mp hf⟩, helig, hμ⟩, ?_⟩
  choose job hjob hindex using hcover
  have hv' (t : Task i.1.1) := hv (job t) (hjob t)
  have hp' (t u : Task i.1.1) := (pair_spec i _ rs).mp hp (job t) (hjob t) (job u) (hjob u)
  refine ⟨fun t => (job t).2.1, fun t => (job t).2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simpa only [eligible, hindex t] using (hv' t).2.1
  · intro t u hne hsame
    have hij : (job t).1 ≠ (job u).1 := by
      rwa [hindex t, hindex u, ne_eq, Fin.val_inj]
    have htime := (hp' t u).1 hij hsame
    rw [taskLength_one hunit, taskLength_one hunit]
    change (job t).2.1 + 1 ≤ (job u).2.1 ∨ (job u).2.1 + 1 ≤ (job t).2.1
    omega
  · intro t
    simpa only [releaseDate, hindex t] using (hv' t).2.2.1
  · intro t u htu
    have he : ((job t).1, (job u).1) ∈ i.1.1.2.2.1 := by
      simpa only [hindex t, hindex u, Prec] using htu
    have hlt := (hp' t u).2 he
    rw [taskLength_one hunit]
    change (job t).2.1 + 1 ≤ (job u).2.1
    omega
  · intro t
    have hlt := (hv' t).2.2.2
    rw [taskLength_one hunit]
    change (job t).2.1 + 1 ≤ i.1.1.2.2.2
    omega

private def scheduleRows (i : Instance) (σ a : Task i.1.1 → ℕ) : List Row :=
  List.ofFn fun t => (t.val, σ t, a t)

private theorem mem_scheduleRows {i : Instance} {σ a : Task i.1.1 → ℕ} {r : Row} :
    r ∈ scheduleRows i σ a ↔ ∃ t : Task i.1.1, (t.val, σ t, a t) = r := by
  simp [scheduleRows, List.mem_ofFn]

private theorem check_complete (i : Instance) (σ a : Task i.1.1 → ℕ)
    (wf : WellFormed i) (he : ∀ t, a t ∈ eligible i t)
    (hc : ∀ t u, t ≠ u → a t = a u →
      σ t + taskLength i.1.1 t ≤ σ u ∨ σ u + taskLength i.1.1 u ≤ σ t)
    (hr : ∀ t, releaseDate i.1 t ≤ σ t)
    (hp : ∀ t u, Prec i.1.1 t u → σ t + taskLength i.1.1 t ≤ σ u)
    (hK : ∀ t, σ t + taskLength i.1.1 t ≤ i.1.1.2.2.2) :
    verifierCheck.holds (i, i.1.1.1.length, scheduleRows i σ a) := by
  obtain ⟨⟨⟨hunit, hm, hedges, ho, hpos⟩, hrel, hforest⟩, helig, hμ⟩ := wf
  let rs := scheduleRows i σ a
  have hbound : ∀ r ∈ rs, r.1 < i.1.1.1.length := by
    intro r h
    obtain ⟨t, rfl⟩ := mem_scheduleRows.mp h
    exact t.isLt
  have hcover (t : Task i.1.1) : ∃ r ∈ rs, r.1 = t.val :=
    ⟨_, mem_scheduleRows.mpr ⟨t, rfl⟩, rfl⟩
  refine ⟨⟨rfl, hrel, helig, List.length_ofFn⟩, (adjacent_iff _ _ hbound).mpr ?_,
    (data_spec i rs).mpr ⟨hunit, hm, hpos, hedges, hμ⟩,
    (order_spec i rs hbound hcover).mpr ho, (forest_spec i rs hbound hcover).mpr hforest,
    (row_spec i _ rs).mpr ?_, (pair_spec i _ rs).mpr ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro j k hj hk hjk
    simpa [rs, scheduleRows] using hjk
  · intro r h
    obtain ⟨t, rfl⟩ := mem_scheduleRows.mp h
    have ht := hK t
    rw [taskLength_one hunit] at ht
    refine ⟨t.isLt, he t, hr t, ?_⟩
    change σ t < i.1.1.2.2.2
    omega
  · intro r h s hs
    obtain ⟨t, rfl⟩ := mem_scheduleRows.mp h
    obtain ⟨u, rfl⟩ := mem_scheduleRows.mp hs
    constructor
    · intro hne hsame
      have ht := hc t u (fun e => hne (congrArg Fin.val e)) hsame
      rw [taskLength_one hunit, taskLength_one hunit] at ht
      change σ t ≠ σ u
      omega
    · intro htu
      have ht := hp t u htu
      rw [taskLength_one hunit] at ht
      change σ t < σ u
      omega

private theorem firstLength (x : Bits) : (firstFrame x).length ≤ x.length := by
  have h := length_frames x
  omega

private theorem inputSize {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    i.1.1.1.length ≤ x.length ∧ i.1.1.2.1.size ≤ x.length + 1 ∧
      i.1.1.2.2.2.size ≤ x.length + 1 := by
  have h₁ := (decode_pair_fields hx).1
  obtain ⟨h₂, _⟩ := decode_pair_fields h₁
  obtain ⟨hl, hrest⟩ := decode_pair_fields h₂
  obtain ⟨hm, hrest'⟩ := decode_pair_fields hrest
  have hK := (decode_pair_fields hrest').2
  have h₂len := (firstLength (firstFrame x)).trans (firstLength x)
  refine ⟨(decoded_list_length_le hl).trans ((firstLength _).trans h₂len), ?_, ?_⟩
  · have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le
      (firstFrame (afterFrame (firstFrame (firstFrame x))))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, decNat hm,
      BinaryNatEncoding.length_encodeNat] at h
    exact h.trans (Nat.add_le_add_right ((firstLength _).trans
      ((length_afterFrame_le _).trans h₂len)) 1)
  · have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le
      (afterFrame (afterFrame (afterFrame (firstFrame (firstFrame x)))))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, decNat hK,
      BinaryNatEncoding.length_encodeNat] at h
    exact h.trans (Nat.add_le_add_right ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans ((length_afterFrame_le _).trans h₂len))) 1)

private theorem size_mono {m n : ℕ} (h : m ≤ n) : m.size ≤ n.size :=
  Nat.size_le.mpr (h.trans_lt (Nat.size_le.mp (le_refl n.size)))

private theorem size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem rowsLength (rs : List Row) (B : ℕ)
    (h : ∀ r ∈ rs, r.1.size ≤ B ∧ r.2.1.size ≤ B ∧ r.2.2.size ≤ B) :
    (bitEncode rs).length ≤ rs.length * (10 * B + 5) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨hr₁, hr₂, hr₃⟩ := h r (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.bitEncode_pair_nat_length]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private noncomputable def certificateBound : Polynomial ℕ :=
  Polynomial.C 20 * (Polynomial.X + 1) ^ 2

private theorem certificate_short {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (wf : WellFormed i) (σ a : Task i.1.1 → ℕ) (he : ∀ t, a t ∈ eligible i t)
    (hK : ∀ t, σ t + taskLength i.1.1 t ≤ i.1.1.2.2.2) :
    (bitEncode (i.1.1.1.length, scheduleRows i σ a)).length ≤ certificateBound.eval x.length := by
  obtain ⟨hn, hm, hd⟩ := inputSize hx
  let B := x.length + 1
  have hb : 1 ≤ B := by omega
  have hn' : i.1.1.1.length ≤ B := hn.trans (Nat.le_succ _)
  have hrow := rowsLength (scheduleRows i σ a) B (fun r hr => by
    obtain ⟨t, rfl⟩ := mem_scheduleRows.mp hr
    change t.val.size ≤ B ∧ (σ t).size ≤ B ∧ (a t).size ≤ B
    refine ⟨(size_le_self _).trans (t.isLt.le.trans hn'), (size_mono ?_).trans hd, ?_⟩
    · exact (Nat.le_add_right _ _).trans (hK t)
    · have ha := he t
      have hmem : eligible i t ∈ i.2 := by
        have ht : t.val < i.2.length := by rw [wf.2.1]; exact t.isLt
        rw [eligible, List.getD_eq_getElem _ _ ht]
        exact List.getElem_mem _
      exact (size_mono ((wf.2.2 _ hmem).2 _ ha).le).trans hm)
  have hl : (scheduleRows i σ a).length = i.1.1.1.length := List.length_ofFn
  rw [hl] at hrow
  change (delimit (bitEncode i.1.1.1.length) ++ bitEncode (scheduleRows i σ a)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hnsize := (size_le_self i.1.1.1.length).trans hn'
  have hmul := Nat.mul_le_mul hn' (show 10 * B + 5 ≤ 15 * B by omega)
  simp only [certificateBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  change _ ≤ 20 * B ^ 2
  have hB := Nat.mul_le_mul_left B hb
  rw [Nat.mul_one] at hB
  rw [show B * (15 * B) = 15 * (B * B) by ac_rfl] at hmul
  rw [pow_two]
  omega

end Helpers

/-- **MPM PARALLEL MACHINES `PMPM|intree; p_i = 1; r_i|C_max` belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem multipurposeParallelMachinesInTreeReleaseMakespan_mem_NP :
    multipurposeParallelMachinesInTreeReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨certificateBound, verify, polyVerify, fun x => ?_⟩
  cases hx : BitstringEncoding.bitDecode (α := Instance) x with
  | none => simp [multipurposeParallelMachinesInTreeReleaseMakespanDec, verify, hx]
  | some i =>
    simp only [multipurposeParallelMachinesInTreeReleaseMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, σ, a, he, hc, hr, hp, hK⟩
      refine ⟨BitstringEncoding.bitEncode (i.1.1.1.length, scheduleRows i σ a),
        certificate_short hx hwf σ a he hK, ?_⟩
      exact (verify_some hx (BitstringEncoding.bitDecode_bitEncode _)).mpr
        (check_complete i σ a hwf he hc hr hp hK)
    · rintro ⟨w, _, hw⟩
      cases hw' : BitstringEncoding.bitDecode (α := Certificate) w with
      | none => simp [verify, hw'] at hw
      | some c => exact check_sound i c.1 c.2 ((verify_some hx hw').mp hw)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan
