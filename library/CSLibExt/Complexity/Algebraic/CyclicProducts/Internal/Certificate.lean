/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.CertificateSecondRows

/-!
# A certificate for the conditional tests

The two tag tests count a pair of weight-two children with their actual joint
observation. The inequalities are checked for every observation, not in mean.

Read the profiles in breadth-first order. The root takes the unrestricted input.
Each successive profile corresponds to one card of a preceding row, including
both occurrences of its child when that row splits its input into halves.

The table was found by numerical optimisation of the splitting frequencies
and terminal tag laws, followed by rounding. No optimiser or floating-point
quantity enters the proof. The checks below use integer arithmetic and verify
every conditional weight sum and every multiplicity after rounding.
-/

set_option autoImplicit false
set_option Elab.async false

@[expose] public section

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

/-- This is the proposed upper bound on `log 7` in ticks. -/
abbrev logSeven : ℕ := 1945910200

/-- A verified table has the prescribed root and child order, passes the shape and active
normalisation tests, and meets the entropy, volume and cost budgets. -/
structure Verified (rs : List Row) : Prop where
  root : (rs.head?.map Row.source) = some ⟨3, ⟨0, 0, 0⟩, freeSlots, [], []⟩
  balanced : (rs.flatMap fun r => r.cards.map Card.child) = (rs.drop 1).map Row.source
  shape : (rs.all Row.checkShape) = true
  normalized : (rs.all fun r => r.source.terminal || r.checkNorm) = true
  entropy : (rs.map Row.entropy).sum = totalEntropy
  vol : (rs.map Row.volume).sum = totalVolume
  x : (rs.map Row.totalX).sum ≤ (costCeiling : ℤ)
  y : (rs.map fun r => r.totalSide false).sum ≤ (costCeiling : ℤ)
  z : (rs.map fun r => r.totalSide true).sum ≤ (costCeiling : ℤ)

private def row199 : Row :=
  ⟨shape199, [], ([], [], []),
    [56404134],
    [0]⟩

private def row200 : Row :=
  ⟨shape200, [], ([], [], []),
    [1118239938],
    [1609437908]⟩

private def row201 : Row :=
  ⟨shape201, [], ([], [], []),
    [1118239938],
    [1609437908]⟩

private def row202 : Row :=
  ⟨shape202, [], ([], [], []),
    [56404134],
    [1609437908]⟩

private def row203 : Row :=
  ⟨shape203, [], ([], [], []),
    [472673342],
    [0]⟩

private def row204 : Row :=
  ⟨shape204, [], ([], [], []),
    [648776176098],
    [1609437908]⟩

private def row205 : Row :=
  ⟨shape205, [], ([], [], []),
    [648776176098],
    [1609437908]⟩

private def row206 : Row :=
  ⟨shape206, [], ([], [], []),
    [472673342],
    [1609437908]⟩

private def row207 : Row :=
  ⟨shape207, [], ([], [], []),
    [437379750],
    [1609437908]⟩

private def row208 : Row :=
  ⟨shape208, [], ([], [], []),
    [24630498],
    [0]⟩

private def row209 : Row :=
  ⟨shape209, [], ([], [], []),
    [24630498],
    [1609437908]⟩

private def row210 : Row :=
  ⟨shape210, [], ([], [], []),
    [437379750],
    [1609437908]⟩

private def row211 : Row :=
  ⟨shape211, [], ([], [], []),
    [637571676],
    [0]⟩

private def row212 : Row :=
  ⟨shape212, [], ([], [], []),
    [3843521305632],
    [1609437908]⟩

private def row213 : Row :=
  ⟨shape213, [], ([], [], []),
    [3843521305632],
    [1609437908]⟩

private def row214 : Row :=
  ⟨shape214, [], ([], [], []),
    [637571676],
    [1609437908]⟩

private def row215 : Row :=
  ⟨shape215, [], ([], [], []),
    [553286168082],
    [1609437908]⟩

private def row216 : Row :=
  ⟨shape216, [], ([], [], []),
    [24007804226],
    [0]⟩

private def row217 : Row :=
  ⟨shape217, [], ([], [], []),
    [24007804226],
    [1609437908]⟩

private def row218 : Row :=
  ⟨shape218, [], ([], [], []),
    [553286168082],
    [1609437908]⟩

private def row219 : Row :=
  ⟨shape219, [], ([], [], []),
    [194069890],
    [0]⟩

private def row220 : Row :=
  ⟨shape220, [], ([], [], []),
    [570886254198],
    [1609437908]⟩

private def row221 : Row :=
  ⟨shape221, [], ([], [], []),
    [570886254198],
    [1609437908]⟩

private def row222 : Row :=
  ⟨shape222, [], ([], [], []),
    [194069890],
    [1609437908]⟩

private def row223 : Row :=
  ⟨shape223, [], ([], [], []),
    [3651381427776],
    [1609437908]⟩

private def row224 : Row :=
  ⟨shape224, [], ([], [], []),
    [158035568780],
    [0]⟩

private def row225 : Row :=
  ⟨shape225, [], ([], [], []),
    [158035568780],
    [1609437908]⟩

private def row226 : Row :=
  ⟨shape226, [], ([], [], []),
    [3651381427776],
    [1609437908]⟩

private def row227 : Row :=
  ⟨shape227, [], ([], [], []),
    [378306474],
    [0]⟩

private def row228 : Row :=
  ⟨shape228, [], ([], [], []),
    [8560892786],
    [1609437908]⟩

private def row229 : Row :=
  ⟨shape229, [], ([], [], []),
    [8560892786],
    [1609437908]⟩

private def row230 : Row :=
  ⟨shape230, [], ([], [], []),
    [378306474],
    [1609437908]⟩

private def row231 : Row :=
  ⟨shape231, [], ([], [], []),
    [583673681858],
    [1609437908]⟩

private def row232 : Row :=
  ⟨shape232, [], ([], [], []),
    [22604825914],
    [0]⟩

private def row233 : Row :=
  ⟨shape233, [], ([], [], []),
    [22604825914],
    [1609437908]⟩

private def row234 : Row :=
  ⟨shape234, [], ([], [], []),
    [583673681858],
    [1609437908]⟩

private def row235 : Row :=
  ⟨shape235, [], ([], [], []),
    [11987110038],
    [1609437908]⟩

private def row236 : Row :=
  ⟨shape236, [], ([], [], []),
    [539900534],
    [0]⟩

private def row237 : Row :=
  ⟨shape237, [], ([], [], []),
    [539900534],
    [1609437908]⟩

private def row238 : Row :=
  ⟨shape238, [], ([], [], []),
    [11987110038],
    [1609437908]⟩

private def row239 : Row :=
  ⟨shape239, [], ([], [], []),
    [488923926],
    [0]⟩

private def row240 : Row :=
  ⟨shape240, [], ([], [], []),
    [667995683006],
    [1609437908]⟩

private def row241 : Row :=
  ⟨shape241, [], ([], [], []),
    [667995683006],
    [1609437908]⟩

private def row242 : Row :=
  ⟨shape242, [], ([], [], []),
    [488923926],
    [1609437908]⟩

private def row243 : Row :=
  ⟨shape243, [], ([], [], []),
    [24320072],
    [1609437908]⟩

private def row244 : Row :=
  ⟨shape244, [], ([], [], []),
    [447663972],
    [1609437908]⟩

private def row245 : Row :=
  ⟨shape245, [], ([], [], []),
    [447663972],
    [1609437908]⟩

private def row246 : Row :=
  ⟨shape246, [], ([], [], []),
    [24320072],
    [0]⟩

private def row247 : Row :=
  ⟨shape247, [], ([], [], []),
    [363327915414],
    [0]⟩

private def row248 : Row :=
  ⟨shape248, [], ([], [], []),
    [7632688725378],
    [1609437908]⟩

private def row249 : Row :=
  ⟨shape249, [], ([], [], []),
    [7632688725378],
    [1609437908]⟩

private def row250 : Row :=
  ⟨shape250, [], ([], [], []),
    [363327915414],
    [1609437908]⟩

private def row251 : Row :=
  ⟨shape251, [], ([], [], []),
    [546789407888],
    [1609437908]⟩

private def row252 : Row :=
  ⟨shape252, [], ([], [], []),
    [23801694380],
    [0]⟩

private def row253 : Row :=
  ⟨shape253, [], ([], [], []),
    [23801694380],
    [1609437908]⟩

private def row254 : Row :=
  ⟨shape254, [], ([], [], []),
    [546789407888],
    [1609437908]⟩

private def row255 : Row :=
  ⟨shape255, [], ([], [], []),
    [20764358202],
    [1609437908]⟩

private def row256 : Row :=
  ⟨shape256, [], ([], [], []),
    [521445189722],
    [1609437908]⟩

private def row257 : Row :=
  ⟨shape257, [], ([], [], []),
    [521445189722],
    [1609437908]⟩

private def row258 : Row :=
  ⟨shape258, [], ([], [], []),
    [20764358202],
    [0]⟩

private def row259 : Row :=
  ⟨shape259, [], ([], [], []),
    [85927517984],
    [0]⟩

private def row260 : Row :=
  ⟨shape260, [], ([], [], []),
    [7738513876068],
    [1609437908]⟩

private def row261 : Row :=
  ⟨shape261, [], ([], [], []),
    [7738513876068],
    [1609437908]⟩

private def row262 : Row :=
  ⟨shape262, [], ([], [], []),
    [85927517984],
    [1609437908]⟩

private def row263 : Row :=
  ⟨shape263, [], ([], [], []),
    [7499811882442],
    [1609437908]⟩

private def row264 : Row :=
  ⟨shape264, [], ([], [], []),
    [324629511610],
    [0]⟩

private def row265 : Row :=
  ⟨shape265, [], ([], [], []),
    [324629511610],
    [1609437908]⟩

private def row266 : Row :=
  ⟨shape266, [], ([], [], []),
    [7499811882442],
    [1609437908]⟩

private def row267 : Row :=
  ⟨shape267, [], ([], [], []),
    [154104866292],
    [1609437908]⟩

private def row268 : Row :=
  ⟨shape268, [], ([], [], []),
    [3824140210464],
    [1609437908]⟩

private def row269 : Row :=
  ⟨shape269, [], ([], [], []),
    [3824140210464],
    [1609437908]⟩

private def row270 : Row :=
  ⟨shape270, [], ([], [], []),
    [154104866292],
    [0]⟩

private def row271 : Row :=
  ⟨shape271, [], ([], [], []),
    [374041476],
    [0]⟩

private def row272 : Row :=
  ⟨shape272, [], ([], [], []),
    [590576752436],
    [1609437908]⟩

private def row273 : Row :=
  ⟨shape273, [], ([], [], []),
    [590576752436],
    [1609437908]⟩

private def row274 : Row :=
  ⟨shape274, [], ([], [], []),
    [374041476],
    [1609437908]⟩

private def row275 : Row :=
  ⟨shape275, [], ([], [], []),
    [7744831003696],
    [1609437908]⟩

private def row276 : Row :=
  ⟨shape276, [], ([], [], []),
    [277513079728],
    [0]⟩

private def row277 : Row :=
  ⟨shape277, [], ([], [], []),
    [277513079728],
    [1609437908]⟩

private def row278 : Row :=
  ⟨shape278, [], ([], [], []),
    [7744831003696],
    [1609437908]⟩

private def row279 : Row :=
  ⟨shape279, [], ([], [], []),
    [19582497882],
    [1609437908]⟩

private def row280 : Row :=
  ⟨shape280, [], ([], [], []),
    [489385899058],
    [1609437908]⟩

private def row281 : Row :=
  ⟨shape281, [], ([], [], []),
    [489385899058],
    [1609437908]⟩

private def row282 : Row :=
  ⟨shape282, [], ([], [], []),
    [19582497882],
    [0]⟩

private def row283 : Row :=
  ⟨shape283, [], ([], [], []),
    [637262065978],
    [1609437908]⟩

private def row284 : Row :=
  ⟨shape284, [], ([], [], []),
    [807793478],
    [0]⟩

private def row285 : Row :=
  ⟨shape285, [], ([], [], []),
    [807793478],
    [1609437908]⟩

private def row286 : Row :=
  ⟨shape286, [], ([], [], []),
    [637262065978],
    [1609437908]⟩

private def row287 : Row :=
  ⟨shape287, [], ([], [], []),
    [410346242],
    [1609437908]⟩

private def row288 : Row :=
  ⟨shape288, [], ([], [], []),
    [8835611894],
    [1609437908]⟩

private def row289 : Row :=
  ⟨shape289, [], ([], [], []),
    [8835611894],
    [1609437908]⟩

private def row290 : Row :=
  ⟨shape290, [], ([], [], []),
    [410346242],
    [0]⟩

private def row291 : Row :=
  ⟨shape291, [], ([], [], []),
    [611414624],
    [0]⟩

private def row292 : Row :=
  ⟨shape292, [], ([], [], []),
    [3951280981208],
    [1609437908]⟩

private def row293 : Row :=
  ⟨shape293, [], ([], [], []),
    [3951280981208],
    [1609437908]⟩

private def row294 : Row :=
  ⟨shape294, [], ([], [], []),
    [611414624],
    [1609437908]⟩

private def row295 : Row :=
  ⟨shape295, [], ([], [], []),
    [23442062224],
    [1609437908]⟩

private def row296 : Row :=
  ⟨shape296, [], ([], [], []),
    [587467357644],
    [1609437908]⟩

private def row297 : Row :=
  ⟨shape297, [], ([], [], []),
    [587467357644],
    [1609437908]⟩

private def row298 : Row :=
  ⟨shape298, [], ([], [], []),
    [23442062224],
    [0]⟩

private def row299 : Row :=
  ⟨shape299, [], ([], [], []),
    [77303666418],
    [0]⟩

private def row300 : Row :=
  ⟨shape300, [], ([], [], []),
    [7804108990806],
    [1609437908]⟩

private def row301 : Row :=
  ⟨shape301, [], ([], [], []),
    [7804108990806],
    [1609437908]⟩

private def row302 : Row :=
  ⟨shape302, [], ([], [], []),
    [77303666418],
    [1609437908]⟩

private def row303 : Row :=
  ⟨shape303, [], ([], [], []),
    [3899257545880],
    [1609437908]⟩

private def row304 : Row :=
  ⟨shape304, [], ([], [], []),
    [154753780480],
    [0]⟩

private def row305 : Row :=
  ⟨shape305, [], ([], [], []),
    [154753780480],
    [1609437908]⟩

private def row306 : Row :=
  ⟨shape306, [], ([], [], []),
    [3899257545880],
    [1609437908]⟩

private def row307 : Row :=
  ⟨shape307, [], ([], [], []),
    [305094979942],
    [1609437908]⟩

private def row308 : Row :=
  ⟨shape308, [], ([], [], []),
    [7576317677282],
    [1609437908]⟩

private def row309 : Row :=
  ⟨shape309, [], ([], [], []),
    [7576317677282],
    [1609437908]⟩

private def row310 : Row :=
  ⟨shape310, [], ([], [], []),
    [305094979942],
    [0]⟩

private def row311 : Row :=
  ⟨shape311, [], ([], [], []),
    [169104503752],
    [0]⟩

private def row312 : Row :=
  ⟨shape312, [], ([], [], []),
    [3958342927256],
    [1609437908]⟩

private def row313 : Row :=
  ⟨shape313, [], ([], [], []),
    [3958342927256],
    [1609437908]⟩

private def row314 : Row :=
  ⟨shape314, [], ([], [], []),
    [169104503752],
    [1609437908]⟩

private def row315 : Row :=
  ⟨shape315, [], ([], [], []),
    [7851940971982],
    [1609437908]⟩

private def row316 : Row :=
  ⟨shape316, [], ([], [], []),
    [105271180082],
    [0]⟩

private def row317 : Row :=
  ⟨shape317, [], ([], [], []),
    [105271180082],
    [1609437908]⟩

private def row318 : Row :=
  ⟨shape318, [], ([], [], []),
    [7851940971982],
    [1609437908]⟩

private def row319 : Row :=
  ⟨shape319, [], ([], [], []),
    [308019832828],
    [1609437908]⟩

private def row320 : Row :=
  ⟨shape320, [], ([], [], []),
    [7649192319236],
    [1609437908]⟩

private def row321 : Row :=
  ⟨shape321, [], ([], [], []),
    [7649192319236],
    [1609437908]⟩

private def row322 : Row :=
  ⟨shape322, [], ([], [], []),
    [308019832828],
    [0]⟩

private def row323 : Row :=
  ⟨shape323, [], ([], [], []),
    [4048517315168],
    [1609437908]⟩

private def row324 : Row :=
  ⟨shape324, [], ([], [], []),
    [340768488],
    [0]⟩

private def row325 : Row :=
  ⟨shape325, [], ([], [], []),
    [340768488],
    [1609437908]⟩

private def row326 : Row :=
  ⟨shape326, [], ([], [], []),
    [4048517315168],
    [1609437908]⟩

private def row327 : Row :=
  ⟨shape327, [], ([], [], []),
    [23466360442],
    [1609437908]⟩

private def row328 : Row :=
  ⟨shape328, [], ([], [], []),
    [588065580710],
    [1609437908]⟩

private def row329 : Row :=
  ⟨shape329, [], ([], [], []),
    [588065580710],
    [1609437908]⟩

private def row330 : Row :=
  ⟨shape330, [], ([], [], []),
    [23466360442],
    [0]⟩

private def row331 : Row :=
  ⟨shape331, [], ([], [], []),
    [186490174],
    [0]⟩

private def row332 : Row :=
  ⟨shape332, [], ([], [], []),
    [573502869154],
    [1609437908]⟩

private def row333 : Row :=
  ⟨shape333, [], ([], [], []),
    [573502869154],
    [1609437908]⟩

private def row334 : Row :=
  ⟨shape334, [], ([], [], []),
    [186490174],
    [1609437908]⟩

private def row335 : Row :=
  ⟨shape335, [], ([], [], []),
    [150546332172],
    [1609437908]⟩

private def row336 : Row :=
  ⟨shape336, [], ([], [], []),
    [3736648759492],
    [1609437908]⟩

private def row337 : Row :=
  ⟨shape337, [], ([], [], []),
    [3736648759492],
    [1609437908]⟩

private def row338 : Row :=
  ⟨shape338, [], ([], [], []),
    [150546332172],
    [0]⟩

private def row339 : Row :=
  ⟨shape339, [], ([], [], []),
    [231306390],
    [0]⟩

private def row340 : Row :=
  ⟨shape340, [], ([], [], []),
    [559843057946],
    [1609437908]⟩

private def row341 : Row :=
  ⟨shape341, [], ([], [], []),
    [559843057946],
    [1609437908]⟩

private def row342 : Row :=
  ⟨shape342, [], ([], [], []),
    [231306390],
    [1609437908]⟩

private def row343 : Row :=
  ⟨shape343, [], ([], [], []),
    [536118393368],
    [1609437908]⟩

private def row344 : Row :=
  ⟨shape344, [], ([], [], []),
    [235760596],
    [0]⟩

private def row345 : Row :=
  ⟨shape345, [], ([], [], []),
    [235760596],
    [1609437908]⟩

private def row346 : Row :=
  ⟨shape346, [], ([], [], []),
    [536118393368],
    [1609437908]⟩

private def row347 : Row :=
  ⟨shape347, [], ([], [], []),
    [309670861574],
    [1609437908]⟩

private def row348 : Row :=
  ⟨shape348, [], ([], [], []),
    [7690368664066],
    [1609437908]⟩

private def row349 : Row :=
  ⟨shape349, [], ([], [], []),
    [7690368664066],
    [1609437908]⟩

private def row350 : Row :=
  ⟨shape350, [], ([], [], []),
    [309670861574],
    [0]⟩

private def row351 : Row :=
  ⟨shape351, [], ([], [], []),
    [609970708754],
    [1609437908]⟩

private def row352 : Row :=
  ⟨shape352, [], ([], [], []),
    [146891746],
    [0]⟩

private def row353 : Row :=
  ⟨shape353, [], ([], [], []),
    [146891746],
    [1609437908]⟩

private def row354 : Row :=
  ⟨shape354, [], ([], [], []),
    [609970708754],
    [1609437908]⟩

private def row355 : Row :=
  ⟨shape355, [], ([], [], []),
    [154648787518],
    [1609437908]⟩

private def row356 : Row :=
  ⟨shape356, [], ([], [], []),
    [3837538315898],
    [1609437908]⟩

private def row357 : Row :=
  ⟨shape357, [], ([], [], []),
    [3837538315898],
    [1609437908]⟩

private def row358 : Row :=
  ⟨shape358, [], ([], [], []),
    [154648787518],
    [0]⟩

private def row359 : Row :=
  ⟨shape359, [], ([], [], []),
    [431866268],
    [0]⟩

private def row360 : Row :=
  ⟨shape360, [], ([], [], []),
    [11872541720],
    [1609437908]⟩

private def row361 : Row :=
  ⟨shape361, [], ([], [], []),
    [11872541720],
    [1609437908]⟩

private def row362 : Row :=
  ⟨shape362, [], ([], [], []),
    [431866268],
    [1609437908]⟩

private def row363 : Row :=
  ⟨shape363, [], ([], [], []),
    [22269455008],
    [1609437908]⟩

private def row364 : Row :=
  ⟨shape364, [], ([], [], []),
    [559699576936],
    [1609437908]⟩

private def row365 : Row :=
  ⟨shape365, [], ([], [], []),
    [559699576936],
    [1609437908]⟩

private def row366 : Row :=
  ⟨shape366, [], ([], [], []),
    [22269455008],
    [0]⟩

private def row367 : Row :=
  ⟨shape367, [], ([], [], []),
    [12373915268],
    [1609437908]⟩

private def row368 : Row :=
  ⟨shape368, [], ([], [], []),
    [408939896],
    [0]⟩

private def row369 : Row :=
  ⟨shape369, [], ([], [], []),
    [408939896],
    [1609437908]⟩

private def row370 : Row :=
  ⟨shape370, [], ([], [], []),
    [12373915268],
    [1609437908]⟩

private def row371 : Row :=
  ⟨shape371, [], ([], [], []),
    [22956020158],
    [1609437908]⟩

private def row372 : Row :=
  ⟨shape372, [], ([], [], []),
    [576216335554],
    [1609437908]⟩

private def row373 : Row :=
  ⟨shape373, [], ([], [], []),
    [576216335554],
    [1609437908]⟩

private def row374 : Row :=
  ⟨shape374, [], ([], [], []),
    [22956020158],
    [0]⟩

private def row375 : Row :=
  ⟨shape375, [], ([], [], []),
    [540987606],
    [1609437908]⟩

private def row376 : Row :=
  ⟨shape376, [], ([], [], []),
    [13160911298],
    [1609437908]⟩

private def row377 : Row :=
  ⟨shape377, [], ([], [], []),
    [13160911298],
    [1609437908]⟩

private def row378 : Row :=
  ⟨shape378, [], ([], [], []),
    [540987606],
    [0]⟩

private def rows : List Row :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13,
   row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26,
   row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39,
   row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52,
   row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63, row64, row65,
   row66, row67, row68, row69, row70, row71, row72, row73, row74, row75, row76, row77, row78,
   row79, row80, row81, row82, row83, row84, row85, row86, row87, row88, row89, row90, row91,
   row92, row93, row94, row95, row96, row97, row98, row99, row100, row101, row102, row103,
   row104, row105, row106, row107, row108, row109, row110, row111, row112, row113, row114,
   row115, row116, row117, row118, row119, row120, row121, row122, row123, row124, row125,
   row126, row127, row128, row129, row130, row131, row132, row133, row134, row135, row136,
   row137, row138, row139, row140, row141, row142, row143, row144, row145, row146, row147,
   row148, row149, row150, row151, row152, row153, row154, row155, row156, row157, row158,
   row159, row160, row161, row162, row163, row164, row165, row166, row167, row168, row169,
   row170, row171, row172, row173, row174, row175, row176, row177, row178, row179, row180,
   row181, row182, row183, row184, row185, row186, row187, row188, row189, row190, row191,
   row192, row193, row194, row195, row196, row197, row198, row199, row200, row201, row202,
   row203, row204, row205, row206, row207, row208, row209, row210, row211, row212, row213,
   row214, row215, row216, row217, row218, row219, row220, row221, row222, row223, row224,
   row225, row226, row227, row228, row229, row230, row231, row232, row233, row234, row235,
   row236, row237, row238, row239, row240, row241, row242, row243, row244, row245, row246,
   row247, row248, row249, row250, row251, row252, row253, row254, row255, row256, row257,
   row258, row259, row260, row261, row262, row263, row264, row265, row266, row267, row268,
   row269, row270, row271, row272, row273, row274, row275, row276, row277, row278, row279,
   row280, row281, row282, row283, row284, row285, row286, row287, row288, row289, row290,
   row291, row292, row293, row294, row295, row296, row297, row298, row299, row300, row301,
   row302, row303, row304, row305, row306, row307, row308, row309, row310, row311, row312,
   row313, row314, row315, row316, row317, row318, row319, row320, row321, row322, row323,
   row324, row325, row326, row327, row328, row329, row330, row331, row332, row333, row334,
   row335, row336, row337, row338, row339, row340, row341, row342, row343, row344, row345,
   row346, row347, row348, row349, row350, row351, row352, row353, row354, row355, row356,
   row357, row358, row359, row360, row361, row362, row363, row364, row365, row366, row367,
   row368, row369, row370, row371, row372, row373, row374, row375, row376, row377, row378]

set_option maxRecDepth 8192

set_option maxHeartbeats 16000000 in
-- All group shapes, mirrored weights and leaf cardinalities are checked together.
private theorem shape_valid : rows.all Row.checkShape = true := by decide +kernel

set_option maxHeartbeats 16000000 in
-- The kernel checks all conditional probabilities, including every pair of tags.
private theorem weights_valid : (rows.all fun r => r.source.terminal || r.checkNorm) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
-- This sums the integer budgets of all the rows in the certificate.
private theorem verified : Verified rows where
  root := rfl
  balanced := rfl
  shape := shape_valid
  normalized := weights_valid
  entropy := by decide +kernel
  vol := by decide +kernel
  x := by decide +kernel
  y := by decide +kernel
  z := by decide +kernel

/-- There exists a finite list of rows satisfying `Verified`. -/
theorem checked_table : ∃ rs, Verified rs := ⟨rows, verified⟩

/-- The natural logarithm of seven is at most `logSeven / unitCost`. -/
theorem seven_bound : Real.log 7 ≤ (logSeven : ℝ) / unitCost := by
  have h : 7 * above logSeven rounds ≤ digits := by decide +kernel
  have hu := (discount_bounds logSeven).2
  have u : (above logSeven rounds : ℝ) / digits ≤ (7 : ℝ)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast h
  have e := hu.trans u
  unfold discount at e
  rw [neg_div, Real.exp_neg, inv_le_inv₀ (by positivity) (by norm_num)] at e
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr e

end Cslib.Complexity.Algebraic.CyclicProducts.Internal
