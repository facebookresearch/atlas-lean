/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AdditionalKeyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Databases.ClosureCertificates
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.Flatten

/-!
# ADDITIONAL KEY belongs to NP

Every yes-instance admits a certificate obtained by filtering the scheme list. The verifier
checks the proposed key and every given key by computing attribute closure, first for the key
and then with each single attribute omitted. It compares names by their decoded values and
never enumerates the universe of attributes, whose size is encoded in binary.

A pass scans the remaining dependencies. It consumes each enabled dependency, appending its
right side to the known attributes, and saves the others for the next pass. Each inner step
is length nonincreasing even on malformed input. Each pass either consumes a dependency or
starts with the full closure already known. Thus both loops can use bounded iteration on the
encoded state, independently of the number of possible attribute names.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AdditionalKey

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Databases Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyUndelimitIsSome)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MinimumEquivalentDigraph (list_frames)

private abbrev Bits := List Bool
private abbrev pack (x y : Bits) := delimit x ++ y

/-! ### Reading sets of names -/

private theorem allOn {α : Type} [BitstringEncoding α] {x c : Bits} {l : List α}
    {P : Bits → Bits → Bool} {Q : α → Prop} (hx : bitDecode x = some l)
    (h : ∀ b a, a ∈ l → bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ l, Q a := by
  obtain ⟨ps, rfl, hp⟩ := list_frames hx
  simp only [allF, undelimitBlocks_flatten_delimit]
  clear hx
  induction hp with
  | nil => simp
  | @cons p a ps l ha _ ih =>
    rw [List.all_cons, Bool.and_eq_true, List.forall_mem_cons, h p a (by simp) ha]
    exact and_congr_right fun _ => ih (fun b y hy => h b y (List.mem_cons_of_mem _ hy))

variable {n : ℕ}

private def Names (x : Bits) (S : Finset (Fin n)) : Prop :=
  ∃ l : List ℕ, bitDecode x = some l ∧ (∀ a ∈ l, a < n) ∧ attrs n l = S

private theorem Names.empty : Names [] (∅ : Finset (Fin n)) :=
  ⟨[], rfl, by simp, by ext; simp [attrs]⟩

private theorem Names.append {x y : Bits} {S T : Finset (Fin n)} (h : Names x S)
    (k : Names y T) : Names (x ++ y) (S ∪ T) := by
  obtain ⟨l, hl, bl, rfl⟩ := h
  obtain ⟨m, hm, bm, rfl⟩ := k
  refine ⟨l ++ m, ?_, fun a ha => (List.mem_append.mp ha).elim (bl a) (bm a),
    by ext; simp [attrs]⟩
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hl hm ⊢
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hp,
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hq, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit]
  simp

private theorem Names.all {x c : Bits} {S : Finset (Fin n)} (h : Names x S)
    {P : Bits → Bits → Bool} {Q : Fin n → Prop}
    (hp : ∀ b (a : Fin n), decodeNat b = a.val → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ S, Q a := by
  obtain ⟨l, hl, bl, rfl⟩ := h
  have e := allOn (P := P) (c := c) (Q := fun a => ∀ ha : a < n, Q ⟨a, ha⟩) hl
    (fun b a ha hb => by simpa [bl a ha] using hp b ⟨a, bl a ha⟩ (Option.some.inj hb))
  rw [e]
  constructor
  · intro H a ha
    exact H a.val (Finset.mem_filter.mp ha).2 a.isLt
  · intro H a ha hlt
    exact H ⟨a, hlt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)

private def containsName (x a : Bits) : Bool :=
  anyF (fun u v => decide (decodeNat u = decodeNat v)) a x

private theorem Names.contains {x a : Bits} {S : Finset (Fin n)} (h : Names x S)
    {i : Fin n} (hi : decodeNat a = i.val) : containsName x a = true ↔ i ∈ S := by
  obtain ⟨l, hl, -, rfl⟩ := h
  rw [containsName, anyF_decode (Q := fun j => decide (decodeNat a = j)) hl
    (fun b j hb => by rw [Option.some.inj hb])]
  simp [attrs, hi]

private theorem polyContains {x a : Bits → Bits} (hx : IsPolyTime x) (ha : IsPolyTime a) :
    IsPolyTime fun s => containsName (x s) (a s) :=
  polyAnyF (P := fun u v => decide (decodeNat u = decodeNat v))
    (polyNatEq polyFirstFrame polyAfterFrame) ha hx

/-- The context contains an omitted name, the seed list and the names derived so far.
Only the seed is subject to the omission. -/
private def known (c a : Bits) : Bool :=
  (!decide (decodeNat a = decodeNat (firstFrame c)) &&
    containsName (firstFrame (afterFrame c)) a) || containsName (afterFrame (afterFrame c)) a

private def Context (c : Bits) (S : Finset (Fin n)) : Prop :=
  ∃ a k y K Y, c = pack a (pack k y) ∧ Names k K ∧ Names y Y ∧
    K.filter (fun i => i.val ≠ decodeNat a) ∪ Y = S

private theorem Context.add {c y : Bits} {S T : Finset (Fin n)} (h : Context c S)
    (hy : Names y T) : Context (c ++ y) (S ∪ T) := by
  obtain ⟨a, k, z, K, Z, rfl, hk, hz, rfl⟩ := h
  exact ⟨a, k, z ++ y, K, Z ∪ T, by simp [pack], hk, hz.append hy, by simp [Finset.union_assoc]⟩

private theorem Context.test {c x : Bits} {S T : Finset (Fin n)} (h : Context c S)
    (hx : Names x T) : allF known c x = true ↔ T ⊆ S := by
  refine hx.all (Q := fun i => i ∈ S) ?_
  obtain ⟨a, k, z, K, Z, rfl, hk, hz, rfl⟩ := h
  intro b i hi
  simp [known, pack, hk.contains hi, hz.contains hi, hi, and_comm]

private theorem polyKnown : IsPolyTime fun s => known (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  exact combine Bool.or (combine Bool.and (polyNotB (polyNatEq r (f.comp f)))
    (polyContains ((f.comp r).comp f) r)) (polyContains ((f.comp r).comp r) r)

/-! ### Two bounded loops on bit strings -/

/-- Process the first pending dependency, moving it to the skipped list or transferring
its right side to the context. Return the empty word if either list frame is incomplete. -/
private def step (s : Bits) : Bits :=
  let t := firstFrame s
  let d := firstFrame t
  let u := afterFrame s
  let c := afterFrame u
  if (undelimit s).isSome && (undelimit u).isSome then
    if (undelimit t).isSome then
      if allF known c (firstFrame d) then pack (afterFrame t) (u ++ afterFrame d)
      else pack (afterFrame t) (pack (pack d (firstFrame u)) c)
    else pack [] u
  else []

private theorem step_length (s : Bits) : (step s).length ≤ s.length := by
  unfold step
  dsimp only
  split
  next h =>
    rw [Bool.and_eq_true] at h
    obtain ⟨hs, hu⟩ := h
    obtain ⟨⟨t, u⟩, ht⟩ := Option.isSome_iff_exists.mp hs
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp ht] at hu ⊢
    rw [afterFrame_delimit] at hu
    obtain ⟨⟨b, c⟩, hb⟩ := Option.isSome_iff_exists.mp hu
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hb]
    simp only [firstFrame_delimit, afterFrame_delimit]
    split
    next h =>
      obtain ⟨⟨d, l⟩, hd⟩ := Option.isSome_iff_exists.mp h
      rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hd]
      have := length_afterFrame_le d
      split <;> simp only [pack, firstFrame_delimit, afterFrame_delimit, List.length_append,
        length_delimit] <;> omega
    next => simp [pack, length_delimit]
  next => exact Nat.zero_le _

private theorem polyStep : IsPolyTime step := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have d := f.comp f
  have c := r.comp r
  exact polyIte (combine Bool.and polyUndelimitIsSome (r.comp polyUndelimitIsSome))
    (polyIte (f.comp polyUndelimitIsSome)
      (polyIte (polyAllF polyKnown c (d.comp f))
        (polyPack (f.comp r) (polyAppend r (d.comp r)))
        (polyPack (f.comp r) (polyPack (polyPack d (r.comp f)) c)))
      (polyPack (polyConst []) r)) (polyConst [])

private def loop (f : Bits → Bits) (s : Bits) := f^[(bitEncode s).length + 1] s

private theorem polyLoop {f : Bits → Bits} (hf : IsPolyTime f) (k : ℕ)
    (h : ∀ s, (f s).length ≤ s.length + k) : IsPolyTime (loop f) := by
  refine hf.iterate (3 * k) fun s => ?_
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have := h s
  omega

private def start (s : Bits) := pack (firstFrame s) (pack [] (afterFrame s))
private def sweep (s : Bits) := afterFrame (loop step (start s))

private theorem sweep_length (s : Bits) : (sweep s).length ≤ s.length + 2 := by
  have h (k : ℕ) : (step^[k] (start s)).length ≤ (start s).length := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (step_length _).trans ih
  refine (length_afterFrame_le _).trans ((h _).trans ?_)
  have := length_frames s
  simp only [start, pack, List.length_append, length_delimit, List.length_nil]
  omega

private theorem polySaturate : IsPolyTime (loop sweep) := by
  have h : IsPolyTime start := polyPack polyFirstFrame (polyPack (polyConst []) polyAfterFrame)
  exact polyLoop ((h.comp (polyLoop polyStep 0 step_length)).comp polyAfterFrame) 2 sweep_length

/-! ### Correctness of the closure computation -/

/-- A list of pending dependencies, keeping the raw encodings of both sides. -/
private inductive Rules (n : ℕ) : Bits → List (FD (Fin n)) → Prop
  | nil : Rules n [] []
  | cons {d t : Bits} {g : FD (Fin n)} {L : List (FD (Fin n))} :
      Names (firstFrame d) g.lhs → Names (afterFrame d) g.rhs → Rules n t L →
      Rules n (pack d t) (g :: L)

private theorem Rules.length {t : Bits} {L : List (FD (Fin n))} (h : Rules n t L) :
    L.length ≤ t.length := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ _ ih =>
    simp only [pack, List.length_cons, List.length_append, length_delimit]
    omega

private abbrev Dependencies := List (List ℕ × List ℕ)
private def Bounded (n : ℕ) (l : List ℕ) := ∀ a ∈ l, a < n
private def Valid (n : ℕ) (D : Dependencies) := ∀ p ∈ D, Bounded n p.1 ∧ Bounded n p.2

private theorem rules_of_decode {t : Bits} {D : Dependencies} (ht : bitDecode t = some D)
    (hv : Valid n D) : ∃ L, Rules n t L ∧ L.toFinset = deps n D := by
  obtain ⟨ps, rfl, hp⟩ := list_frames ht
  clear ht
  refine ⟨D.map (fun p => ⟨attrs n p.1, attrs n p.2⟩), ?_, rfl⟩
  induction hp with
  | nil => exact .nil
  | @cons b p ps l hb _ ih =>
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    obtain ⟨b₁, b₂⟩ := hv p (by simp)
    exact .cons ⟨_, h₁, b₁, rfl⟩ ⟨_, h₂, b₂, rfl⟩ (ih fun d hd => hv d (by simp [hd]))

variable {F : Finset (FD (Fin n))} {X S : Finset (Fin n)}

/-- The known names lie between the seed and its closure. A dependency not pending has
already contributed its right side. -/
private structure Inv (F : Finset (FD (Fin n))) (X : Finset (Fin n)) (L : List (FD (Fin n)))
    (S : Finset (Fin n)) : Prop where
  seed : X ⊆ S
  sound : S ⊆ attrClosure F X
  pending : ∀ g ∈ L, g ∈ F
  covered : ∀ g ∈ F, g ∈ L ∨ g.rhs ⊆ S

private theorem Inv.fire {g : FD (Fin n)} {L : List (FD (Fin n))}
    (h : Inv F X (g :: L) S) (hg : g.lhs ⊆ S) : Inv F X L (S ∪ g.rhs) := by
  refine ⟨h.seed.trans Finset.subset_union_left, Finset.union_subset h.sound
    (rhs_subset_attrClosure (h.pending g (by simp)) (hg.trans h.sound)),
    fun f hf => h.pending f (List.mem_cons_of_mem _ hf), ?_⟩
  intro f hf
  rcases h.covered f hf with hmem | hs
  · rcases List.mem_cons.mp hmem with rfl | hm
    · exact Or.inr Finset.subset_union_right
    · exact Or.inl hm
  · exact Or.inr (hs.trans Finset.subset_union_left)

private theorem Inv.skip {g : FD (Fin n)} {L D : List (FD (Fin n))}
    (h : Inv F X ((g :: L) ++ D) S) : Inv F X (L ++ g :: D) S := by
  have e (f : FD (Fin n)) : f ∈ L ++ g :: D ↔ f ∈ (g :: L) ++ D := by
    simp only [List.mem_append, List.mem_cons]; tauto
  exact ⟨h.seed, h.sound, fun f hf => h.pending f ((e f).mp hf),
    fun f hf => (h.covered f hf).imp_left (e f).mpr⟩

/-- After an entire scan, either the pending list shrank or no dependency in the input
was enabled. The second list holds dependencies skipped earlier in this scan. -/
private theorem scan_rules {t : Bits} {L : List (FD (Fin n))} (ht : Rules n t L)
    {b c : Bits} {D : List (FD (Fin n))} (hb : Rules n b D) (hc : Context c S)
    (hi : Inv F X (L ++ D) S) {k : ℕ} (hk : L.length ≤ k) :
    ∃ u v M T, step^[k] (pack t (pack b c)) = pack [] (pack u v) ∧ Rules n u M ∧
      Context v T ∧ Inv F X M T ∧ S ⊆ T ∧ M.length ≤ L.length + D.length ∧
      (M.length < L.length + D.length ∨ ∀ g ∈ L, ¬ g.lhs ⊆ S) := by
  induction ht generalizing b c D S k with
  | nil =>
    have he : step (pack [] (pack b c)) = pack [] (pack b c) := by
      simp only [step, pack, undelimit_delimit, afterFrame_delimit, firstFrame_delimit,
        Option.isSome_some, Bool.and_self, ite_true]
      rfl
    exact ⟨b, c, D, S, Function.iterate_fixed he k, hb, hc, hi, le_rfl, by simp, by simp⟩
  | @cons d t g L hl hr ht ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hlen : L.length ≤ k := Nat.le_of_succ_le_succ hk
      rw [Function.iterate_succ_apply]
      have he : step (pack (pack d t) (pack b c)) =
          if allF known c (firstFrame d) then pack t (pack b (c ++ afterFrame d))
          else pack t (pack (pack d b) c) := by
        simp only [step, pack, undelimit_delimit, afterFrame_delimit, firstFrame_delimit,
          Option.isSome_some, Bool.and_self, ite_true, List.append_assoc]
      rw [he]
      split
      next h =>
        have hfire := Inv.fire (L := L ++ D) hi ((hc.test hl).mp h)
        obtain ⟨u, v, M, T, e, hu, hv, hI, hs, hm, -⟩ := ih hb (hc.add hr) hfire hlen
        exact ⟨u, v, M, T, e, hu, hv, hI, Finset.subset_union_left.trans hs,
          by simp only [List.length_cons]; omega, Or.inl (by simp only [List.length_cons]; omega)⟩
      next h =>
        obtain ⟨u, v, M, T, e, hu, hv, hI, hs, hm, hp⟩ :=
          ih (.cons hl hr hb) hc hi.skip hlen
        simp only [List.length_cons] at hm hp ⊢
        refine ⟨u, v, M, T, e, hu, hv, hI, hs, by omega, ?_⟩
        rcases hp with hlt | hnone
        · exact Or.inl (by omega)
        · exact Or.inr (List.forall_mem_cons.mpr ⟨mt (hc.test hl).mpr h, hnone⟩)

private theorem saturate {t c : Bits} {L : List (FD (Fin n))} (ht : Rules n t L)
    (hc : Context c S) (hi : Inv F X L S) {k : ℕ} (hk : L.length ≤ k ∨ attrClosure F X ⊆ S) :
    Context (afterFrame (sweep^[k] (pack t c))) (attrClosure F X) := by
  induction k generalizing t c L S with
  | zero =>
    have h : attrClosure F X ⊆ S := by
      rcases hk with hk | hk
      · have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
        exact attrClosure_subset_of_closed hi.seed fun g hg _ =>
          (hi.covered g hg).resolve_left (by simp [hnil])
      · exact hk
    rw [Function.iterate_zero_apply, pack, afterFrame_delimit, le_antisymm h hi.sound]
    exact hc
  | succ k ih =>
    have hlen : L.length ≤ (bitEncode (start (pack t c))).length + 1 := by
      have := ht.length
      simp only [length_bitEncode_bits, start, pack, firstFrame_delimit, afterFrame_delimit,
        List.length_append, length_delimit, List.length_nil]
      omega
    obtain ⟨u, v, M, T, e, hu, hv, hI, hs, -, hp⟩ :=
      scan_rules ht .nil hc (by simpa using hi : Inv F X (L ++ []) S) hlen
    have he : sweep (pack t c) = pack u v := by
      unfold sweep loop
      have hstart : start (pack t c) = pack t (pack [] c) := by simp [start, pack]
      rw [← hstart] at e
      rw [e, pack, afterFrame_delimit]
    rw [Function.iterate_succ_apply, he]
    apply ih hu hv hI
    rcases hk with hk | hk
    · rcases hp with hp | hp
      · have : M.length < L.length := by simpa using hp
        exact Or.inl (by omega)
      · right
        exact (attrClosure_subset_of_closed hi.seed fun g hg hl =>
          (hi.covered g hg).resolve_left fun hm => hp g hm hl).trans hs
    · exact Or.inr (hk.trans hs)

/-! ### Testing scheme keys -/

/-- The triple contains the dependencies, scheme and key. Omit the name `a` from the seed. -/
private def reaches (q a : Bits) : Bool :=
  let state := pack (firstFrame q) (pack a (pack (afterFrame (afterFrame q)) []))
  allF known (afterFrame (loop sweep state)) (firstFrame (afterFrame q))

private theorem reaches_iff {t r k : Bits} {D : Dependencies} {R K : Finset (Fin n)}
    (ht : bitDecode t = some D) (hv : Valid n D) (hr : Names r R) (hk : Names k K) (a : Bits) :
    reaches (pack t (pack r k)) a = true ↔
      Derives (deps n D) ⟨K.filter (fun i => i.val ≠ decodeNat a), R⟩ := by
  obtain ⟨L, hL, he⟩ := rules_of_decode ht hv
  let Y := K.filter (fun i => i.val ≠ decodeNat a)
  have hc : Context (pack a (pack k [])) Y :=
    ⟨a, k, [], K, ∅, rfl, hk, Names.empty, Finset.union_empty _⟩
  have hi : Inv (deps n D) Y L Y :=
    ⟨le_rfl, subset_attrClosure _ _, fun g hg => he ▸ List.mem_toFinset.mpr hg,
      fun g hg => Or.inl (List.mem_toFinset.mp (he.symm ▸ hg))⟩
  have hlen : L.length ≤ (bitEncode (pack t (pack a (pack k [])))).length + 1 := by
    have := hL.length
    simp only [length_bitEncode_bits, pack, List.length_append, length_delimit]
    omega
  simp only [reaches, pack, firstFrame_delimit, afterFrame_delimit, derives_iff_subset_attrClosure]
  exact (saturate hL hc hi (Or.inl hlen)).test hr

private def inRange (N l : Bits) : Bool :=
  allF (fun x a => decide (decodeNat a < decodeNat x)) N l

private theorem inRange_iff {N l : Bits} {as : List ℕ} (hN : decodeNat N = n)
    (hl : bitDecode l = some as) : inRange N l = true ↔ Bounded n as := by
  apply allOn hl
  intro b a _ hb
  simp [Option.some.inj hb, hN]

private theorem subset_iff {r k : Bits} {R K : Finset (Fin n)} (hr : Names r R)
    (hk : Names k K) : allF containsName r k = true ↔ K ⊆ R :=
  hk.all (Q := fun i => i ∈ R) fun _ _ hi => hr.contains hi

/-- Omitting `n` leaves all names present. Each omission from `k` removes every occurrence
of that name, even when the raw encodings differ. -/
private def keyCheck (N t r k : Bits) : Bool :=
  let q := pack t (pack r k)
  inRange N k && (allF containsName r k && (reaches q N &&
    allF (fun p a => !reaches p a) q k))

private theorem keyCheck_iff {N t r k : Bits} {D : Dependencies} {R : Finset (Fin n)}
    {l : List ℕ} (hN : decodeNat N = n) (ht : bitDecode t = some D) (hv : Valid n D)
    (hr : Names r R) (hl : bitDecode k = some l) :
    keyCheck N t r k = true ↔ Bounded n l ∧ IsKey (deps n D) R (attrs n l) := by
  simp only [keyCheck, Bool.and_eq_true, inRange_iff hN hl, IsKey, isSchemeKey_iff]
  refine and_congr_right fun hb => ?_
  have hk : Names k (attrs n l) := ⟨_, hl, hb, rfl⟩
  have hfull : (attrs n l).filter (fun i => i.val ≠ decodeNat N) = attrs n l := by
    exact Finset.filter_true_of_mem fun i _ => hN.symm ▸ i.isLt.ne
  rw [subset_iff hr hk, reaches_iff ht hv hr hk, hfull]
  refine and_congr_right fun _ => and_congr_right fun _ => hk.all ?_
  intro b i hi
  have he : (attrs n l).filter (fun j => j.val ≠ decodeNat b) = (attrs n l).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, hi, ne_eq, Fin.val_inj, and_comm]
  rw [Bool.not_eq_true', ← Bool.not_eq_true, reaches_iff ht hv hr hk, he]

private def validPair (N d : Bits) : Bool :=
  inRange N (firstFrame d) && inRange N (afterFrame d)

private def given (q k : Bits) : Bool :=
  let w := afterFrame (afterFrame (afterFrame q))
  keyCheck (firstFrame q) (firstFrame (afterFrame q)) (firstFrame (afterFrame (afterFrame q))) k &&
    !(allF containsName k w && allF containsName w k)

private def check (x w : Bits) : Bool :=
  let N := firstFrame x
  let t := firstFrame (afterFrame x)
  let r := firstFrame (afterFrame (afterFrame x))
  let keys := afterFrame (afterFrame (afterFrame x))
  allF validPair N t && (inRange N r && (keyCheck N t r w &&
    allF given (pack N (pack t (pack r w))) keys))

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := AdditionalKeyInstance) p.1).isSome &&
    (bitDecode (α := List ℕ) p.2).isSome && check p.1 p.2

private theorem given_iff {N t r w k : Bits} {D : Dependencies} {R W : Finset (Fin n)}
    {l : List ℕ} (hN : decodeNat N = n) (ht : bitDecode t = some D) (hv : Valid n D)
    (hr : Names r R) (hw : Names w W) (hl : bitDecode k = some l) :
    given (pack N (pack t (pack r w))) k = true ↔
      (Bounded n l ∧ IsKey (deps n D) R (attrs n l)) ∧ attrs n l ≠ W := by
  simp only [given, pack, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    keyCheck_iff hN ht hv hr hl]
  refine and_congr_right fun h => ?_
  have hk : Names k (attrs n l) := ⟨_, hl, h.1, rfl⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, subset_iff hk hw, subset_iff hw hk]
  exact not_congr ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

private theorem verify_iff {x w : Bits} {i : AdditionalKeyInstance} {l : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) :
    verify (x, w) = true ↔ WellFormed i ∧ Bounded i.1 l ∧
      IsKey (deps i.1 i.2.1) (attrs i.1 i.2.2.1) (attrs i.1 l) ∧
      attrs i.1 l ∉ i.2.2.2.map (attrs i.1) := by
  obtain ⟨n, D, R, K⟩ := i
  obtain ⟨hN, h₁⟩ := decode_pair_fields hx
  obtain ⟨ht, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hr, hk⟩ := decode_pair_fields h₂
  have hn : decodeNat (firstFrame x) = n := Option.some.inj hN
  have hvalid : allF validPair (firstFrame x) (firstFrame (afterFrame x)) = true ↔ Valid n D := by
    apply allOn ht
    intro b p _ hp
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    rw [validPair, Bool.and_eq_true, inRange_iff hn ha, inRange_iff hn hb]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true, hvalid,
    inRange_iff hn hr, WellFormed]
  by_cases hv : Valid n D
  · by_cases hb : Bounded n R
    · have hR : Names (firstFrame (afterFrame (afterFrame x))) (attrs n R) := ⟨_, hr, hb, rfl⟩
      rw [keyCheck_iff hn ht hv hR hw]
      constructor
      · rintro ⟨_, _, ⟨bl, hkey⟩, hall⟩
        have hW : Names w (attrs n l) := ⟨_, hw, bl, rfl⟩
        have hg := (allOn hk (fun _ _ _ h => given_iff hn ht hv hR hW h)).mp hall
        refine ⟨⟨hv, hb, fun k h => (hg k h).1⟩, bl, hkey, ?_⟩
        rintro h
        obtain ⟨k, h, he⟩ := List.mem_map.mp h
        exact (hg k h).2 he
      · rintro ⟨⟨_, _, hg⟩, bl, hkey, hnew⟩
        have hW : Names w (attrs n l) := ⟨_, hw, bl, rfl⟩
        exact ⟨hv, hb, ⟨bl, hkey⟩, (allOn hk (fun _ _ _ h => given_iff hn ht hv hR hW h)).mpr
          fun k h => ⟨hg k h, fun he => hnew (List.mem_map.mpr ⟨k, h, he⟩)⟩⟩
    · exact iff_of_false (fun h => hb h.2.1) (fun h => hb h.1.2.1)
  · exact iff_of_false (fun h => hv h.1) (fun h => hv h.1.1)

/-! ### Polynomial running time -/

private theorem polyReaches {q a : Bits → Bits} (hq : IsPolyTime q) (ha : IsPolyTime a) :
    IsPolyTime fun s => reaches (q s) (a s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have init := polyPack (hq.comp f) (polyPack ha (polyPack ((hq.comp r).comp r) (polyConst [])))
  exact polyAllF polyKnown ((init.comp polySaturate).comp r) ((hq.comp r).comp f)

private theorem polyInRange {N l : Bits → Bits} (hN : IsPolyTime N) (hl : IsPolyTime l) :
    IsPolyTime fun s => inRange (N s) (l s) :=
  polyAllF (P := fun x a => decide (decodeNat a < decodeNat x))
    (polyNatLt polyAfterFrame polyFirstFrame) hN hl

private theorem polySubset {r k : Bits → Bits} (hr : IsPolyTime r) (hk : IsPolyTime k) :
    IsPolyTime fun s => allF containsName (r s) (k s) :=
  polyAllF (polyContains polyFirstFrame polyAfterFrame) hr hk

private theorem polyKeyCheck {N t r k : Bits → Bits} (hN : IsPolyTime N) (ht : IsPolyTime t)
    (hr : IsPolyTime r) (hk : IsPolyTime k) :
    IsPolyTime fun s => keyCheck (N s) (t s) (r s) (k s) := by
  have q := polyPack ht (polyPack hr hk)
  exact combine Bool.and (polyInRange hN hk) (combine Bool.and (polySubset hr hk)
    (combine Bool.and (polyReaches q hN) (polyAllF (P := fun p a => !reaches p a)
      (polyNotB (polyReaches polyFirstFrame polyAfterFrame)) q hk)))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have pair : IsPolyTime fun s => validPair (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyInRange f (r.comp f)) (polyInRange f (r.comp r))
  have hW := ((f.comp r).comp r).comp r
  have hg : IsPolyTime fun s => given (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyKeyCheck (f.comp f) ((f.comp r).comp f) (((f.comp r).comp r).comp f) r)
      (polyNotB (combine Bool.and (polySubset r hW) (polySubset hW r)))
  have hN := hx.comp f
  have ht := (hx.comp r).comp f
  have hR := ((hx.comp r).comp r).comp f
  have hK := ((hx.comp r).comp r).comp r
  exact combine Bool.and (polyAllF pair hN ht) (combine Bool.and (polyInRange hN hR)
    (combine Bool.and (polyKeyCheck hN ht hR hw)
      (polyAllF hg (polyPack hN (polyPack ht (polyPack hR hw))) hK)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have names := polyDecodable_list polyDecodable_nat
  have inst : PolyDecodable AdditionalKeyInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod names names))
      (polyDecodable_prod names (polyDecodable_list names)))
  have h := combine Bool.and (combine Bool.and (inst _ hx) (names _ hw)) (polyCheck hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun p => ?_
  obtain ⟨x, w⟩ := p
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Certificate size and membership -/

/-- Select occurrences from the scheme rather than enumerating all attribute names. -/
private theorem short_key {x : Bits} {i : AdditionalKeyInstance} (hx : bitDecode x = some i)
    {K : Finset (Fin i.1)} (hs : K ⊆ attrs i.1 i.2.2.1) :
    ∃ l : List ℕ, Bounded i.1 l ∧ attrs i.1 l = K ∧ (bitEncode l).length ≤ 3 * x.length := by
  let p (a : ℕ) := decide (a ∈ K.image Fin.val)
  refine ⟨i.2.2.1.filter p, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true (List.mem_filter.mp ha).2)
    exact j.isLt
  · ext j
    simp only [attrs, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter, p,
      decide_eq_true_eq, Finset.mem_image, Fin.val_inj, exists_eq_right]
    exact and_iff_right_of_imp fun hj => (Finset.mem_filter.mp (hs hj)).2
  · obtain ⟨_, h₁⟩ := decode_pair_fields hx
    obtain ⟨_, h₂⟩ := decode_pair_fields h₁
    obtain ⟨hr, _⟩ := decode_pair_fields h₂
    have hsub : (i.2.2.1.filter p).Sublist i.2.2.1 := List.filter_sublist
    have hsize : (bitEncode (i.2.2.1.filter p)).length ≤ (bitEncode i.2.2.1).length :=
      ((hsub.map bitEncode).map delimit).flatten.length_le
    refine hsize.trans ((Cslib.Complexity.PolynomialEncoding.decoded_list_nat_encode_length_le
      hr).trans ?_)
    have := length_frames x
    have := length_frames (afterFrame x)
    have := length_frames (afterFrame (afterFrame x))
    omega

/-- **ADDITIONAL KEY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem additionalKey_mem_NP :
    additionalKeyDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 3 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := AdditionalKeyInstance) x with
  | none => simp [additionalKeyDec, hx, verify]
  | some i =>
    simp only [additionalKeyDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, K, hs, hnew, hd, hm⟩
      obtain ⟨l, bl, he, hlen⟩ := short_key hx hs
      refine ⟨bitEncode l, by simpa using hlen, (verify_iff hx (bitDecode_bitEncode l)).mpr ?_⟩
      rw [he]
      exact ⟨hi, bl, ⟨hs, hd, hm⟩, hnew⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some l =>
        obtain ⟨hi, _, ⟨hs, hd, hm⟩, hnew⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, attrs i.1 l, hs, hnew, hd, hm⟩

end MetaMathlibExt.Complexity.NPComplete.AdditionalKey
