/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CLUSTERING belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS9] CLUSTERING;
P. Brucker, "On the complexity of clustering problems", in *Optimization and Operations
Research* (R. Henn, B. Korte, and W. Oettli, eds.), Lecture Notes in Economics and
Mathematical Systems 157, Springer (1978), 45-54, doi:10.1007/978-3-642-95322-4_5;
T. F. Gonzalez, "Clustering to minimize the maximum intercluster distance", Theoretical
Computer Science 38 (1985), 293-306, doi:10.1016/0304-3975(85)90224-5.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# CLUSTERING belongs to NP

INSTANCE: a finite set `X`, a distance `d(x, y) ∈ ℤ₀⁺` for each pair `x, y ∈ X`, and two
positive integers `K` and `B`. QUESTION: is there a partition of `X` into disjoint sets
`X₁, ..., X_K` such that, for `1 ≤ i ≤ K` and all pairs `x, y ∈ Xᵢ`, `d(x, y) ≤ B`?

Elements are `0, ..., n - 1`; the distance is a symmetric `n × n` matrix with zero diagonal.
The partition is a surjective block map `c : Fin n → Fin K`.

* `clustering_mem_NP`: CLUSTERING belongs to NP. The certificate is the number `n` of elements,
  the index list `[0, ..., n - 1]`, and the list of block numbers `c 0, ..., c (n - 1)`. The
  block map is onto `Fin K` exactly when its values are below `K`, include `0`, and include
  `b + 1` whenever they include `b` and `b + 1 < K`; so `K` is never enumerated, and a
  yes-instance has `K ≤ n`, which keeps the certificate quadratic in the input length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Clustering

/-- An instance: the rows of the distance matrix (`n` rows of length `n`), the number of
parts `K`, and the bound `B`. -/
abbrev ClusteringInstance := List (List ℕ) × ℕ × ℕ

/-- The distance `d(x, y)`: entry `(x, y)` of the matrix (`0` outside it). -/
def distance (i : ClusteringInstance) (x y : ℕ) : ℕ := (i.1.getD x []).getD y 0

/-- Well-formedness of an instance: the matrix is square, symmetric, and zero on the diagonal,
and `0 < K`, `0 < B`. -/
def WellFormed (i : ClusteringInstance) : Prop :=
  (∀ row ∈ i.1, row.length = i.1.length) ∧
    (∀ x < i.1.length, ∀ y < i.1.length, distance i x y = distance i y x) ∧
    (∀ x < i.1.length, distance i x x = 0) ∧ 0 < i.2.1 ∧ 0 < i.2.2

/-- Some surjective assignment `c` of the `n` elements to `K` parts puts only elements at
distance at most `B` into a common part. -/
def ClusteringFeasible (i : ClusteringInstance) : Prop :=
  ∃ c : Fin i.1.length → Fin i.2.1, Function.Surjective c ∧
    ∀ x y, c x = c y → distance i x y ≤ i.2.2

open Classical in
/-- CLUSTERING as a decision problem over bitstrings. -/
noncomputable def clusteringDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ClusteringInstance) x with
  | some i => decide (WellFormed i ∧ ClusteringFeasible i)
  | none => false

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Instance := ClusteringInstance
private abbrev Certificate := ℕ × List ℕ × List ℕ

/-! ### Checks on framed encodings -/

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- A map on payloads that implements a function on successfully decoded inputs. -/
private structure EncodedMap (f : α → β) where
  run : Bits → Bits
  poly : IsPolyTime run
  sound : ∀ {x a}, bitDecode x = some a → bitDecode (run x) = some (f a)

/-- A Boolean check that implements a predicate on successfully decoded inputs. -/
private structure EncodedTest (P : α → Prop) where
  run : Bits → Bool
  poly : IsPolyTime run
  sound : ∀ {x a}, bitDecode x = some a → (run x = true ↔ P a)

namespace EncodedMap

private def id : EncodedMap (id : α → α) :=
  ⟨fun x => x, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun h => h⟩

private def const (b : β) : EncodedMap (fun _ : α => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode b⟩

private def comp {f : α → β} {g : β → γ} (g' : EncodedMap g) (f' : EncodedMap f) :
    EncodedMap (fun a => g (f a)) :=
  ⟨fun x => g'.run (f'.run x), f'.poly.comp g'.poly, fun h => g'.sound (f'.sound h)⟩

private def fst : EncodedMap (Prod.fst : α × β → α) where
  run := firstFrame
  poly := polyFirstFrame
  sound := by rintro x ⟨a, b⟩ h; exact (decode_pair_fields h).1

private def snd : EncodedMap (Prod.snd : α × β → β) where
  run := afterFrame
  poly := polyAfterFrame
  sound := by rintro x ⟨a, b⟩ h; exact (decode_pair_fields h).2

private theorem decode_pack {x y : Bits} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, q) =>
      match bitDecode (α := α) p, bitDecode (α := β) q with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp [hx, hy]

private def pair {f : α → β} {g : α → γ} (f' : EncodedMap f) (g' : EncodedMap g) :
    EncodedMap (fun a => (f a, g a)) :=
  ⟨fun x => delimit (f'.run x) ++ g'.run x, polyPack f'.poly g'.poly,
    fun h => decode_pack (f'.sound h) (g'.sound h)⟩

private theorem decode_nat {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n :=
  Option.some.inj h

private theorem decode_cons {x y : Bits} {a : α} {as : List α}
    (hx : bitDecode x = some a) (hy : bitDecode y = some as) :
    bitDecode (delimit x ++ y) = some (a :: as) := by
  change (undelimitBlocks y).bind (List.mapM bitDecode) = _ at hy
  obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp hy
  rw [blocks_decode_sound hb]
  change (undelimitBlocks (([x] ++ bs).map delimit).flatten).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  simp [hx, hd]

private theorem decode_single {x : Bits} {a : α} (hx : bitDecode x = some a) :
    bitDecode (delimit x) = some [a] := by
  have h : bitDecode ([] : Bits) = some ([] : List α) := rfl
  simpa only [List.append_nil] using decode_cons hx h

private def atD (fallback : α) : EncodedMap (fun p : List α × ℕ => p.1.getD p.2 fallback) where
  run x := if frameLt (afterFrame x) (firstFrame x) then
    frameAt (afterFrame x) (firstFrame x) else bitEncode fallback
  poly := polyIte (polyFrameLt polyAfterFrame polyFirstFrame)
    (polyFrameAt polyAfterFrame polyFirstFrame) (polyConst _)
  sound := by
    rintro x ⟨l, j⟩ hx
    obtain ⟨hl, hj⟩ := decode_pair_fields hx
    have he := decode_nat hj
    subst j
    rw [frameLt_decode hl]
    by_cases h : decodeNat (afterFrame x) < l.length
    · simpa [h, List.getD_eq_getElem] using frameAt_decode hl h
    · simp [h]

private def add : EncodedMap (fun p : ℕ × ℕ => p.1 + p.2) where
  run x := firstFrame (Partition.reduceToSubsetSum
    (delimit (firstFrame x) ++ delimit (afterFrame x)))
  poly := (polyPack polyFirstFrame (polyAfterFrame.comp polyDelimit)).comp
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)
  sound := by
    rintro x ⟨a, b⟩ hx
    obtain ⟨ha, hb⟩ := decode_pair_fields hx
    have h : bitDecode (delimit (firstFrame x) ++ delimit (afterFrame x)) = some [a, b] :=
      decode_cons ha (decode_single hb)
    change bitDecode (firstFrame (Partition.reduceToSubsetSum
      (delimit (firstFrame x) ++ delimit (afterFrame x)))) = _
    rw [Partition.reduceToSubsetSum, h]
    simpa [Cslib.Complexity.Karp.encodeSS] using bitDecode_bitEncode (a + b)

end EncodedMap

namespace EncodedTest

private def and {P Q : α → Prop} (p : EncodedTest P) (q : EncodedTest Q) :
    EncodedTest (fun a => P a ∧ Q a) :=
  ⟨fun x => p.run x && q.run x, IsPolyTime.combine Bool.and p.poly q.poly,
    fun h => by simp [p.sound h, q.sound h]⟩

private def imp {P Q : α → Prop} (p : EncodedTest P) (q : EncodedTest Q) :
    EncodedTest (fun a => P a → Q a) := by
  classical
  refine ⟨fun x => !p.run x || q.run x, IsPolyTime.combine Bool.or (polyNotB p.poly) q.poly, ?_⟩
  intro x a h
  simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, p.sound h, q.sound h]
  tauto

private def not {P : α → Prop} (p : EncodedTest P) : EncodedTest (fun a => ¬P a) :=
  ⟨fun x => !p.run x, polyNotB p.poly, fun h => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, p.sound h]⟩

private def eq {f g : α → ℕ} (f' : EncodedMap f) (g' : EncodedMap g) :
    EncodedTest (fun a => f a = g a) :=
  ⟨fun x => decide (decodeNat (f'.run x) = decodeNat (g'.run x)), polyNatEq f'.poly g'.poly,
    fun h => by simp [EncodedMap.decode_nat (f'.sound h), EncodedMap.decode_nat (g'.sound h)]⟩

private def lt {f g : α → ℕ} (f' : EncodedMap f) (g' : EncodedMap g) :
    EncodedTest (fun a => f a < g a) :=
  ⟨fun x => decide (decodeNat (f'.run x) < decodeNat (g'.run x)), polyNatLt f'.poly g'.poly,
    fun h => by simp [EncodedMap.decode_nat (f'.sound h), EncodedMap.decode_nat (g'.sound h)]⟩

private def le {f g : α → ℕ} (f' : EncodedMap f) (g' : EncodedMap g) :
    EncodedTest (fun a => f a ≤ g a) := by
  simpa only [Nat.not_lt] using not (lt g' f')

private def countEq {f : α → List β} {n : α → ℕ} (f' : EncodedMap f) (n' : EncodedMap n) :
    EncodedTest (fun a => (f a).length = n a) :=
  ⟨fun x => frameCountEq (n'.run x) (f'.run x), polyFrameCountEq n'.poly f'.poly,
    fun h => by simp [frameCountEq_decode (f'.sound h), EncodedMap.decode_nat (n'.sound h)]⟩

private theorem eq_decide {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) :
    b = decide P := by
  by_cases hp : P
  · simpa [hp] using h.mpr hp
  · simpa [hp, Bool.not_eq_true] using fun hb => hp (h.mp hb)

private def all {f : α → List β} {P : α × β → Prop} (f' : EncodedMap f) (p : EncodedTest P) :
    EncodedTest (fun a => ∀ b ∈ f a, P (a, b)) := by
  classical
  refine ⟨fun x => allF (fun c y => p.run (delimit c ++ y)) x (f'.run x), ?_, ?_⟩
  · apply polyAllF (P := fun c y => p.run (delimit c ++ y)) _ (EncodedMap.id (α := α)).poly f'.poly
    exact (polyPack polyFirstFrame polyAfterFrame).comp p.poly
  · intro x a hx
    rw [allF_decode (f'.sound hx) (Q := fun b => decide (P (a, b)))]
    · simp
    · intro y b hy
      exact eq_decide (p.sound (EncodedMap.decode_pack hx hy))

private def any {f : α → List β} {P : α × β → Prop} (f' : EncodedMap f) (p : EncodedTest P) :
    EncodedTest (fun a => ∃ b ∈ f a, P (a, b)) := by
  classical
  refine ⟨fun x => anyF (fun c y => p.run (delimit c ++ y)) x (f'.run x), ?_, ?_⟩
  · apply polyAnyF (P := fun c y => p.run (delimit c ++ y)) _ (EncodedMap.id (α := α)).poly f'.poly
    exact (polyPack polyFirstFrame polyAfterFrame).comp p.poly
  · intro x a hx
    rw [anyF_decode (f'.sound hx) (Q := fun b => decide (P (a, b)))]
    · simp
    · intro y b hy
      exact eq_decide (p.sound (EncodedMap.decode_pack hx hy))

end EncodedTest

/-! ### The check -/

local notation "M" => EncodedMap
local notation "T" => EncodedTest

open EncodedMap (fst snd pair atD const)

/-- The distance entry `d(u, v)` of an instance. -/
private def dist {f : α → Instance} {a b : α → ℕ} (i : M f) (u : M a) (v : M b) :
    M (fun q => distance (f q) (a q) (b q)) :=
  (atD 0).comp (pair ((atD []).comp (pair (fst.comp i) u)) v)

private def successor {f : α → ℕ} (a : M f) : M (fun q => f q + 1) :=
  EncodedMap.add.comp (pair a (const 1))

/-- The values of `l` are exactly the naturals below `b`, in the form of a local check. -/
private def covers {l : α → List ℕ} {b : α → ℕ} (l' : M l) (b' : M b) :
    T (fun a => 0 ∈ l a ∧ ∀ x ∈ l a, x < b a ∧ (x + 1 < b a → x + 1 ∈ l a)) := by
  apply EncodedTest.and
  · simpa only [exists_eq_right] using
      (EncodedTest.any l' (EncodedTest.eq snd (const 0)) : T (fun a => ∃ x ∈ l a, x = 0))
  · have nextMem : T (fun p : α × ℕ => p.2 + 1 ∈ l p.1) := by
      simpa only [exists_eq_right] using
        (EncodedTest.any (l'.comp fst) (EncodedTest.eq snd (successor (snd.comp fst))) :
          T (fun p : α × ℕ => ∃ y ∈ l p.1, y = p.2 + 1))
    exact EncodedTest.all l' (EncodedTest.and (EncodedTest.lt snd (b'.comp fst))
      (EncodedTest.imp (EncodedTest.lt (successor snd) (b'.comp fst)) nextMem))

/-- The checked conditions on an instance `(rows, K, B)` and a certificate `(n, is, cs)`. -/
private def Checked (q : Instance × Certificate) : Prop :=
  (0 ∈ q.2.2.1 ∧ ∀ x ∈ q.2.2.1, x < q.2.1 ∧ (x + 1 < q.2.1 → x + 1 ∈ q.2.2.1)) ∧
    (0 ∈ q.2.2.2 ∧ ∀ x ∈ q.2.2.2, x < q.1.2.1 ∧ (x + 1 < q.1.2.1 → x + 1 ∈ q.2.2.2)) ∧
    q.1.1.length = q.2.1 ∧
    (∀ r ∈ q.1.1, (r : List ℕ).length = q.2.1) ∧
    q.2.2.2.length = q.2.1 ∧
    (∀ x ∈ q.2.2.1, distance q.1 x x = 0) ∧
    (∀ x ∈ q.2.2.1, ∀ y ∈ q.2.2.1, distance q.1 x y = distance q.1 y x ∧
      (q.2.2.2.getD x 0 = q.2.2.2.getD y 0 → distance q.1 x y ≤ q.1.2.2)) ∧
    0 < q.1.2.1 ∧ 0 < q.1.2.2

private def check : T Checked := by
  let n : M (fun q : Instance × Certificate => q.2.1) := fst.comp snd
  let is : M (fun q : Instance × Certificate => q.2.2.1) := fst.comp (snd.comp snd)
  let cs : M (fun q : Instance × Certificate => q.2.2.2) := snd.comp (snd.comp snd)
  let rows : M (fun q : Instance × Certificate => q.1.1) := fst.comp fst
  let parts : M (fun q : Instance × Certificate => q.1.2.1) := fst.comp (snd.comp fst)
  let bound : M (fun q : Instance × Certificate => q.1.2.2) := snd.comp (snd.comp fst)
  refine EncodedTest.and (covers is n) ?_
  refine EncodedTest.and (covers cs parts) ?_
  refine EncodedTest.and (EncodedTest.countEq rows n) ?_
  refine EncodedTest.and (EncodedTest.all rows (EncodedTest.countEq snd (n.comp fst))) ?_
  refine EncodedTest.and (EncodedTest.countEq cs n) ?_
  refine EncodedTest.and
    (EncodedTest.all is (EncodedTest.eq (dist (fst.comp fst) snd snd) (const 0))) ?_
  refine EncodedTest.and ?_ (EncodedTest.and (EncodedTest.lt (const 0) parts)
    (EncodedTest.lt (const 0) bound))
  let i : M (fun r : ((Instance × Certificate) × ℕ) × ℕ => r.1.1.1) := fst.comp (fst.comp fst)
  let x : M (fun r : ((Instance × Certificate) × ℕ) × ℕ => r.1.2) := snd.comp fst
  let y : M (fun r : ((Instance × Certificate) × ℕ) × ℕ => r.2) := snd
  let c : M (fun r : ((Instance × Certificate) × ℕ) × ℕ => r.1.1.2.2.2) :=
    cs.comp (fst.comp fst)
  exact EncodedTest.all is (EncodedTest.all (is.comp fst)
    (EncodedTest.and (EncodedTest.eq (dist i x y) (dist i y x))
      (EncodedTest.imp (EncodedTest.eq ((atD 0).comp (pair c x)) ((atD 0).comp (pair c y)))
        (EncodedTest.le (dist i x y) (bound.comp (fst.comp fst))))))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance × Certificate) (delimit q.1 ++ q.2)).isSome &&
    check.run (delimit q.1 ++ q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hm := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  have hn := polyDecodable_nat
  have hi : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list hn))
    (polyDecodable_prod hn hn)
  have hc : PolyDecodable Certificate := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list hn) (polyDecodable_list hn))
  refine polyFromRaw (IsPolyTime.combine Bool.and ((polyDecodable_prod hi hc) _ hm)
    (hm.comp check.poly)) ?_
  rintro ⟨x, w⟩
  simp [verify, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, unframeBits_encode]

/-! ### Correctness of the checks -/

private theorem mem_covers {l : List ℕ} {b : ℕ}
    (h : 0 ∈ l ∧ ∀ a ∈ l, a < b ∧ (a + 1 < b → a + 1 ∈ l)) (a : ℕ) : a ∈ l ↔ a < b := by
  refine ⟨fun ha => (h.2 a ha).1, ?_⟩
  induction a with
  | zero => exact fun _ => h.1
  | succ a ih => exact fun ha => (h.2 a (ih (by omega))).2 ha

private theorem covers_of_mem {l : List ℕ} {b : ℕ} (h : ∀ a, a ∈ l ↔ a < b) (hb : 0 < b) :
    0 ∈ l ∧ ∀ a ∈ l, a < b ∧ (a + 1 < b → a + 1 ∈ l) :=
  ⟨(h 0).mpr hb, fun a ha => ⟨(h a).mp ha, (h (a + 1)).mpr⟩⟩

private theorem checked_sound {i : Instance} {c : Certificate} (h : Checked (i, c)) :
    WellFormed i ∧ ClusteringFeasible i := by
  obtain ⟨rows, K, B⟩ := i
  obtain ⟨n, is, cs⟩ := c
  obtain ⟨hi, hc, hlen, hrows, hcs, hdiag, hpair, hK, hB⟩ := h
  have his := mem_covers hi
  have hcov := mem_covers hc
  dsimp only at his hcov hlen hrows hcs hdiag hpair hK hB
  subst hlen
  refine ⟨⟨hrows, fun x hx y hy => (hpair x ((his x).2 hx) y ((his y).2 hy)).1,
    fun x hx => hdiag x ((his x).2 hx), hK, hB⟩, ?_⟩
  have hval (x : Fin rows.length) : cs.getD x 0 < K := by
    have hx : (x : ℕ) < cs.length := by rw [hcs]; exact x.isLt
    rw [List.getD_eq_getElem cs 0 hx]
    exact (hcov _).1 (List.getElem_mem _)
  refine ⟨fun x => ⟨cs.getD x 0, hval x⟩, ?_, ?_⟩
  · intro k
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem ((hcov k).2 k.isLt)
    refine ⟨⟨j, by rw [← hcs]; exact hj⟩, Fin.ext ?_⟩
    change cs.getD j 0 = k
    rw [List.getD_eq_getElem cs 0 hj, he]
  · intro x y hxy
    exact (hpair x ((his x).2 x.isLt) y ((his y).2 y.isLt)).2 (congrArg Fin.val hxy)

/-- The certificate of a block map: the element count, the indices, and the block numbers. -/
private def certificateOf (i : Instance) (c : Fin i.1.length → Fin i.2.1) : Certificate :=
  (i.1.length, List.range i.1.length, List.ofFn fun x => (c x : ℕ))

private theorem getD_ofFn {n : ℕ} (f : Fin n → ℕ) {x : ℕ} (hx : x < n) :
    (List.ofFn f).getD x 0 = f ⟨x, hx⟩ := by
  rw [List.getD_eq_getElem _ 0 (by simpa using hx), List.getElem_ofFn]

private theorem checked_complete {i : Instance} (hw : WellFormed i)
    {c : Fin i.1.length → Fin i.2.1} (hs : Function.Surjective c)
    (hc : ∀ x y, c x = c y → distance i x y ≤ i.2.2) :
    Checked (i, certificateOf i c) := by
  obtain ⟨hrows, hsym, hdiag, hK, hB⟩ := hw
  have hn : 0 < i.1.length := by
    obtain ⟨x, _⟩ := hs ⟨0, hK⟩
    exact Nat.zero_lt_of_lt x.isLt
  have his (a : ℕ) : a ∈ List.range i.1.length ↔ a < i.1.length := List.mem_range
  have hcs (a : ℕ) : a ∈ (List.ofFn fun x => (c x : ℕ)) ↔ a < i.2.1 := by
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨x, rfl⟩
      exact (c x).isLt
    · intro ha
      obtain ⟨x, hx⟩ := hs ⟨a, ha⟩
      exact ⟨x, by rw [hx]⟩
  refine ⟨covers_of_mem his hn, covers_of_mem hcs hK, rfl, hrows, by simp [certificateOf],
    fun x hx => hdiag x ((his x).1 hx), fun x hx y hy => ⟨hsym x ((his x).1 hx) y ((his y).1 hy),
      fun he => ?_⟩, hK, hB⟩
  have hx' := (his x).1 hx
  have hy' := (his y).1 hy
  change (List.ofFn fun x => (c x : ℕ)).getD x 0 = (List.ofFn fun x => (c x : ℕ)).getD y 0 at he
  rw [getD_ofFn _ hx', getD_ofFn _ hy'] at he
  exact hc ⟨x, hx'⟩ ⟨y, hy'⟩ (Fin.ext he)

private theorem verify_sound {x w : Bits} {i : Instance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c)
    (h : verify (x, w) = true) : WellFormed i ∧ ClusteringFeasible i :=
  checked_sound ((check.sound (EncodedMap.decode_pack hx hw)).mp (Bool.and_eq_true_iff.mp h).2)

private theorem verify_complete {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {c : Fin i.1.length → Fin i.2.1} (hs : Function.Surjective c)
    (hc : ∀ x y, c x = c y → distance i x y ≤ i.2.2) :
    verify (x, bitEncode (certificateOf i c)) = true := by
  have hd := EncodedMap.decode_pack hx (bitDecode_bitEncode (certificateOf i c))
  exact Bool.and_eq_true_iff.mpr ⟨by simp [hd], (check.sound hd).mpr (checked_complete hw hs hc)⟩

/-! ### Certificate size -/

private noncomputable def certificateBound : Polynomial ℕ :=
  Polynomial.C 16 * (Polynomial.X + 1) ^ 2

private theorem length_certificate {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {c : Fin i.1.length → Fin i.2.1} (hs : Function.Surjective c) :
    (bitEncode (certificateOf i c)).length ≤ certificateBound.eval x.length := by
  obtain ⟨rows, K, B⟩ := i
  let N := x.length + 1
  have hN : 1 ≤ N := by omega
  have hn : rows.length ≤ N := (decoded_fst_list_length_le hx).trans (Nat.le_succ _)
  have hKn : K ≤ rows.length := by
    simpa using Fintype.card_le_of_surjective c hs
  have h₁ : rows.length.size ≤ N :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  have h₂ : (bitEncode (List.range rows.length)).length ≤ N * (2 * N + 1) :=
    (bounded_nat_list_encode_length_le _ _ (by simp) (fun a ha => List.mem_range.mp ha)).trans
      (Nat.mul_le_mul hn (by omega))
  have h₃ : (bitEncode (List.ofFn fun x => (c x : ℕ))).length ≤ N * (2 * N + 1) := by
    refine (bounded_nat_list_encode_length_le _ rows.length (by simp) ?_).trans
      (Nat.mul_le_mul hn (by omega))
    intro a ha
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp ha
    exact (c y).isLt.trans_le hKn
  change (delimit (bitEncode rows.length) ++
    (delimit (bitEncode (List.range rows.length)) ++
      bitEncode (List.ofFn fun x => (c x : ℕ)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  simp only [certificateBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  change _ ≤ 16 * N ^ 2
  have hsq : N ≤ N * N := by simpa using Nat.mul_le_mul_right N hN
  nlinarith only [h₁, h₂, h₃, hN, hsq]

end Helpers

open BitstringEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- **CLUSTERING belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem clustering_mem_NP :
    clusteringDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨certificateBound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ClusteringInstance) x with
  | none =>
    simp only [clusteringDec, hx, Bool.false_eq_true, false_iff]
    rintro ⟨w, _, h⟩
    obtain ⟨⟨i, cert⟩, hd⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp h).1
    have hh := (decode_pair_fields hd).1
    simp [hx] at hh
  | some i =>
    simp only [clusteringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, c, hs, hc⟩
      exact ⟨bitEncode (certificateOf i c), length_certificate hx hs,
        verify_complete hx hw hs hc⟩
    · rintro ⟨w, _, h⟩
      obtain ⟨⟨j, cert⟩, hd⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp h).1
      obtain ⟨hj, hw⟩ := decode_pair_fields hd
      rw [firstFrame_delimit, hx] at hj
      cases Option.some.inj hj
      rw [afterFrame_delimit] at hw
      exact verify_sound hx hw h

end MetaMathlibExt.Complexity.NPComplete.Clustering
