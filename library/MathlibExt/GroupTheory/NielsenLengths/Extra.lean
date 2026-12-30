/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Codes
public import MathlibExt.GroupTheory.NielsenLengths.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The odd one-label contraction and the length equations

For one shared label the antisymmetric matrix uses twice the odd part of
the overlap kernel. To four copies of its contraction add multiples of the
star equations and of sixteen identities for disjoint suffixes. The only
remaining term outside the contraction is a multiple of the initial cost.
-/

@[expose] public section

namespace MathlibExt.NielsenLengths.Evaluator.Extra

private theorem crossed (x y : ℕ) (b : Bool) :
    Odd.crossed x y b = Alignments.word (x,y) (if b then 3 else 2) := by
  have agree : ∀ a : Fin 5 × Bool, ∀ b : Bool,
      let z := ((⟨a.1.val % 3, by omega⟩ : Fin 5), a.2)
      Odd.copyLetter b z = Alignments.placed (if b then 2 else 1) z := by decide +kernel
  unfold Odd.crossed
  cases b <;> simp only [Alignments.word, Alignments.backwards, Odd.baseWord,
    List.map_map, Function.comp_def, Bool.false_eq_true, ↓reduceIte] <;>
    congr 1 <;> apply List.map_congr_left <;> intro a _ <;>
    exact Prod.ext (agree a.1 _) (agree a.2 _)

private theorem twice (D : Cost) (x y : ℕ) :
    Odd.kernel D (x,y) = 2 * block (Alignments.family D) .odd .fresh .fresh (x,y) := by
  have h : Alignments.packet .odd .fresh .fresh = [(0,0),(0,1),(-1,2),(1,3)] := by
    decide +kernel
  rw [← Alignments.packet_value, h]
  simp only [Odd.kernel, crossed, value, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Function.comp_apply, cost, Bool.false_eq_true, ↓reduceIte,
    Int.cast_zero, Int.cast_neg, Int.cast_one]
  ring

private theorem odd_nonneg (D : Cost) (inv : Odd.Invariant D)
    (h : Form (triples (Alignments.family D))) :
    0 ≤ value (fun i => cost D (Odd.decode 4 i)) Odd.coefficients := by
  have f := h.block .odd .fresh .fresh
  apply Odd.coefficients_nonneg D inv
  · intro x y
    rw [twice, twice, f.symm]
  · intro t
    simp only [twice, show ∀ a b : ℝ, a * (2 * b) = 2 * (a*b) from by intros; ring,
      List.sum_map_mul_left]
    exact mul_nonneg (by norm_num) (f.pos t)

/-- One copy of each collected odd coefficient with its four-move decoding. -/
def oddTerms := Odd.coefficients.map fun a => (a.1, Odd.decode 4 a.2)

/-- Expand `c` times the star expression at `i` into signed word costs. -/
def starTerms (i : Fin 5) (c : ℤ) : List (ℤ × Odd.Word) :=
  (fourSigns i 2 ++ fourSigns 2 i).flatMap fun t =>
    [(2*c,[initial]), (-c,Alignments.backwards [initial] ++ [t])]

private theorem star_terms (D : Cost) (i : Fin 5) (c : ℤ) :
    value (cost D) (starTerms i c) = c * starValue D i := by
  generalize e : fourSigns i 2 ++ fourSigns 2 i = l
  unfold starTerms starValue
  rw [e]
  clear e
  induction l with
  | nil => simp [value]
  | cons a t ih =>
    simp only [value, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      List.sum_cons, Int.cast_neg, Int.cast_mul, Int.cast_ofNat] at ih ⊢
    rw [ih]
    ring

/-- For a code of three moves with a disjoint final pair, expand the
four-term correction. All other inputs give the empty combination. -/
def correction (n : ℕ) : List (ℤ × Odd.Word) :=
  match Odd.decode 3 n with
  | [w,a,b] =>
    letI : Decidable (Four a.1.1 a.2.1 b.1.1 b.2.1) := by unfold Four; infer_instance
    if Four a.1.1 a.2.1 b.1.1 b.2.1 then
      [(1,[w,a,b]), (-1,[w,a]), (-1,[w,b]), (1,[w])]
    else []
  | _ => []

private theorem correction_zero (D : Cost) (h : Sequence.Equations D) (n : ℕ) :
    value (cost D) (correction n) = 0 := by
  unfold correction
  split
  · split
    · rename_i w a b _ sep
      simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.cast_one, Int.cast_neg]
      linarith [h.2 w a b sep]
    · rfl
  · rfl

/-- Sixteen integer weights and the associated three-move codes. -/
def weights : List (ℤ × ℕ) :=
  [(-21574843181376379552, 370302), (-10621592491312156384, 320302),
   (19804661060199090864, 640302), (17723874175560170128, 140302), (2195538411453520176, 372602),
   (15983278980767356144, 322602), (7117948504298873216, 642602), (4426563353009662032, 142602),
   (-3689568041572951264, 316302), (15668030368186434464, 546302), (9528768806605717136, 311302),
   (2660668866027445520, 541302), (22510973088748028896, 372102), (12469457234754475136, 322102),
   (563145821725544256, 542202), (5926017202814508640, 542702)]

/-- The scaled odd contraction, the two stars, the initial word and the
weighted disjoint suffix corrections, in that order. -/
def terms : List (ℤ × Odd.Word) :=
  Alignments.scale 4 oddTerms ++ starTerms 0 (-7292002551530539008) ++
    starTerms 1 (-11044994119085586432) ++ [(4000000000000000000,[initial])] ++
    Alignments.substTerms correction weights

private theorem terms_bound (D : Cost) (inv : Odd.Invariant D)
    (h : Form (triples (Alignments.family D))) (eq : Sequence.Equations D)
    (one : cost D [initial] = 1) : 4000000000000000000 ≤ value (cost D) terms := by
  have plus (u v : List (ℤ × Odd.Word)) :
      value (cost D) (u ++ v) = value (cost D) u + value (cost D) v := by simp [value]
  have pos : 0 ≤ value (cost D) oddTerms := by
    simpa only [value, oddTerms, List.map_map, Function.comp_def] using odd_nonneg D inv h
  have zero : value (fun i => value (cost D) (correction i)) weights = 0 := by
    simp [value, show ∀ i, ((correction i).map fun z => (z.1 : ℝ) * cost D z.2).sum = 0
      from correction_zero D eq]
  rw [terms, plus, plus, plus, plus, Alignments.scale_value, star_terms, star_terms,
    eq.1 0 (.inl rfl), eq.1 1 (.inr rfl), Alignments.subst_value, zero]
  norm_num [value, one] at pos ⊢
  linarith

/-- Keys and signed basis witnesses for the terms of the odd contraction
and the supplementary equations. -/
def hints : List ℕ :=
  [5241320, 11345362, 7342310, 9145321, 3146325, 8345317, 35000000, 36000000, 37000000, 38000000,
   39000000, 40000000, 41000000, 42000000, 43000000, 44000000, 45000000, 46000000, 47000000,
   48000000, 49000000, 72000000, 73000000, 74000000, 75000000, 76000000, 77000000, 78000000,
   79000000, 80000000, 81000000, 82000000, 83000000, 84000000, 85000000, 86000000, 87000000,
   88000000, 89000000, 90000000, 111000000, 112000000, 113000000, 114000000, 595000000,
   596000000, 597000000, 598000000, 599000000, 600000000, 601000000, 603000000, 604000000,
   605000000, 606000000, 607000000, 608000000, 609000000, 610000000, 611000000, 612000000,
   754000000, 756000000, 757000000, 758000000, 759000000, 760000000, 761000000, 762000000,
   763000000, 764000000, 765000000, 767000000, 768000000, 769000000, 770000000, 771000000,
   772000000, 773000000, 774000000, 775000000, 1105000000, 1106000000, 1107000000, 1108000000,
   1109000000, 1110000000, 1111000000, 1112000000, 1113000000, 1114000000, 1115000000,
   1116000000, 1117000000, 1118000000, 1119000000, 1365000000, 1366000000, 1367000000,
   1368000000, 1369000000, 1370000000, 1371000000, 1373000000, 1374000000, 1375000000,
   1376000000, 1377000000, 1378000000, 1379000000, 1380000000, 1381000000, 1382000000,
   1383000000, 1384000000, 1461000000, 1462000000, 1463000000, 1464000000, 1465000000,
   1466000000, 1467000000, 1468000000, 1469000000, 1470000000, 1471000000, 1472000000,
   1473000000, 1474000000, 1475000000, 1476000000, 1477000000, 1478000000, 1479000000,
   1480000000, 1481000000, 1482000000, 1483000000, 1484000000, 1485000000, 1486000000,
   1487000000, 1488000000, 1489000000, 1490000000, 1491000000, 1492000000, 1525000000,
   1526000000, 1527000000, 1528000000, 1529000000, 1530000000, 1531000000, 1532000000,
   1533000000, 1534000000, 1535000000, 1536000000, 1537000000, 1538000000, 1600000000,
   1601000000, 1602000000, 1603000000, 1604000000, 1605000000, 1606000000, 1607000000,
   1608000000, 1609000000, 1611000000, 1612000000, 1613000000, 1614000000, 1615000000,
   1616000000, 1617000000, 1618000000, 1619000000, 1620000000, 1621000000, 1622000000,
   1624000000, 1625000000, 1626000000, 1627000000, 1628000000, 1629000000, 1630000000,
   1631000000, 1632000000, 1633000000, 1634000000, 1638000000, 1639000000, 1640000000,
   1641000000, 1643000000, 1644000000, 1645000000, 1646000000, 1647000000, 1648000000,
   1649000000, 1650000000, 1651000000, 1652000000, 1653000000, 1654000000, 1655000000,
   1656000000, 1657000000, 1658000000, 1659000000, 1660000000, 1661000000, 1662000000,
   1663000000, 1664000000, 1665000000, 1666000000, 1667000000, 1668000000, 1669000000,
   1670000000, 1671000000, 1672000000, 1673000000, 1674000000, 1675000000, 1676000000,
   1677000000, 1678000000, 1679000000, 1680000000, 1681000000, 1682000000, 1683000000,
   1684000000, 1685000000, 1686000000, 1687000000, 1688000000, 1689000000, 1690000000,
   1691000000, 1692000000, 1693000000, 1694000000, 1695000000, 1696000000, 1697000000,
   1698000000, 1699000000, 1700000000, 1701000000, 1702000000, 1703000000, 1704000000,
   1705000000, 1706000000, 1707000000, 1708000000, 1709000000, 1710000000, 1711000000,
   1712000000, 1713000000, 1714000000, 1715000000, 1716000000, 1717000000, 1718000000,
   1719000000, 1720000000, 1721000000, 1722000000, 1723000000, 1724000000, 1725000000,
   1726000000, 1727000000, 1728000000, 1729000000, 1730000000, 1731000000, 1732000000,
   1733000000, 1734000000, 1735000000, 1736000000, 1931000000, 1932000000, 1933000000,
   1934000000, 1935000000, 1936000000, 1937000000, 1938000000, 1939000000, 1940000000,
   1941000000, 1942000000, 1943000000, 1944000000, 1945000000, 1946000000, 1947000000,
   1993000000, 1994000000, 1995000000, 1996000000, 1997000000, 1998000000, 1999000000,
   2000000000, 2001000000, 2002000000, 2003000000, 2004000000, 2005000000, 2006000000,
   2007000000, 2008000000, 2009000000, 2010000000, 2011000000, 2012000000, 2119000000,
   2120000000, 2121000000, 2122000000, 2123000000, 2124000000, 2125000000, 2126000000,
   2127000000, 2128000000, 2129000000, 2130000000, 2131000000, 2132000000, 2133000000,
   2134000000, 2148000000, 2149000000, 2150000000, 2151000000, 2152000000, 2153000000,
   2154000000, 2155000000, 2156000000, 2157000000, 2158000000, 2159000000, 2160000000,
   2161000000, 2162000000, 2163000000, 2164000000, 2165000000, 2166000000, 2167000000,
   2168000000, 2169000000, 2170000000, 2171000000, 2172000000, 2173000000, 2174000000,
   2175000000, 2176000000, 2177000000, 2178000000, 2179000000, 2180000000, 2181000000,
   2182000000, 2183000000, 2184000000, 1243215, 8343512, 1243215, 8343012, 1243215, 5343210,
   1243215, 5343710, 1243215, 3143620, 1243215, 7343215, 1243215, 3143120, 1243215, 7343715,
   1243215, 3043206, 1243215, 3043706, 1243215, 7243102, 1243215, 7243602, 1243215, 9043512,
   1243215, 11243526, 1243215, 9043012, 1243215, 11243026, 1243215, 84243251, 8243102, 9145312,
   1243215, 73143251, 8243102, 11345326, 1243215, 113043701, 8243102, 3042356, 1243215, 42043701,
   8243102, 7241352, 1243215, 79342365, 7343265, 9145312, 1243215, 75143251, 7343265, 11345326,
   1243215, 77347365, 7343265, 3042356, 1243215, 43043102, 7343265, 7241352, 1243215, 87043765,
   3043256, 3146370, 1243215, 44043765, 3043256, 5247310, 1243215, 45341307, 7243152, 3146370,
   1243215, 41047301, 7243152, 5247310, 1243215, 86143251, 3143670, 9145312, 1243215, 76143251,
   3143670, 11345326, 1243215, 48148215, 11343526, 5247310, 1243215, 47248215, 9143512, 5247310,
   1243215]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
-- Collect the odd block and verify the 479 signed identifications.
private theorem checked : direct reference terms hints = true := by decide +kernel

/-- Suppose the cost is invariant under inversion and signed basis changes on
both sides, gives the initial move cost one and satisfies both star equations
and the disjoint suffix identity. If the triple kernel is symmetric and nonnegative
on finite integer combinations, the reduced sum is at least four times ten
to the eighteenth. -/
theorem lower (D : Cost) (inv : Odd.Invariant D)
    (h : Form (triples (Alignments.family D))) (eq : Sequence.Equations D)
    (one : cost D [initial] = 1) :
    4000000000000000000 ≤ value (cost D ∘ representative reference) (reduced terms hints) := by
  rw [direct_value inv terms hints checked]
  exact terms_bound D inv h eq one

end MathlibExt.NielsenLengths.Evaluator.Extra
