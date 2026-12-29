/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 32

The intervals cover scaled abscissae from `82794` to `524288`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends4232 : List ℕ :=
  [82833, 82872, 82911, 82950, 82989, 83028, 83067, 83106]

private def ends4240 : List ℕ :=
  [83146, 83186, 83226, 83266, 83307, 83347, 83388, 83429]

private def ends4248 : List ℕ :=
  [83470, 83512, 83554, 83596, 83638, 83680, 83722, 83764]

private def ends4256 : List ℕ :=
  [83806, 83848, 83890, 83932, 83974, 84016, 84057, 84098]

private def ends4264 : List ℕ :=
  [84139, 84180, 84221, 84262, 84302, 84342, 84382, 84423]

private def ends4272 : List ℕ :=
  [84464, 84505, 84546, 84587, 84628, 84669, 84711, 84753]

private def ends4280 : List ℕ :=
  [84795, 84838, 84881, 84924, 84967, 85011, 85055, 85099]

private def ends4288 : List ℕ :=
  [85143, 85187, 85231, 85275, 85318, 85361, 85404, 85447]

private def ends4296 : List ℕ :=
  [85490, 85533, 85575, 85617, 85659, 85701, 85743, 85785]

private def ends4304 : List ℕ :=
  [85827, 85869, 85911, 85953, 85996, 86039, 86082, 86126]

private def ends4312 : List ℕ :=
  [86170, 86214, 86259, 86304, 86350, 86396, 86442, 86488]

private def ends4320 : List ℕ :=
  [86534, 86580, 86625, 86670, 86715, 86759, 86803, 86846]

private def ends4328 : List ℕ :=
  [86889, 86931, 86974, 87017, 87061, 87106, 87152, 87201]

private def ends4336 : List ℕ :=
  [87253, 87310, 87373, 87444, 87526, 87622, 87737, 87877]

private def ends4344 : List ℕ :=
  [88050, 88267, 88543, 88894, 89337, 89884, 90549, 91356]

private def ends4352 : List ℕ :=
  [92333, 93505, 94912, 96595, 98608, 101020, 103918, 107415]

private def ends4360 : List ℕ :=
  [111662, 116865, 123309, 131408, 141776, 155368, 173742, 199599]

private def ends4368 : List ℕ :=
  [238005, 299461, 408884, 524288]

private theorem checked4232 :
    check logs polys 82794 (fourier 82794) ends4232 83106 = true := by
  decide +kernel

private theorem checked4240 :
    check logs polys 83106 (fourier 83106) ends4240 83429 = true := by
  decide +kernel

private theorem checked4248 :
    check logs polys 83429 (fourier 83429) ends4248 83764 = true := by
  decide +kernel

private theorem checked4256 :
    check logs polys 83764 (fourier 83764) ends4256 84098 = true := by
  decide +kernel

private theorem checked4264 :
    check logs polys 84098 (fourier 84098) ends4264 84423 = true := by
  decide +kernel

private theorem checked4272 :
    check logs polys 84423 (fourier 84423) ends4272 84753 = true := by
  decide +kernel

private theorem checked4280 :
    check logs polys 84753 (fourier 84753) ends4280 85099 = true := by
  decide +kernel

private theorem checked4288 :
    check logs polys 85099 (fourier 85099) ends4288 85447 = true := by
  decide +kernel

private theorem checked4296 :
    check logs polys 85447 (fourier 85447) ends4296 85785 = true := by
  decide +kernel

private theorem checked4304 :
    check logs polys 85785 (fourier 85785) ends4304 86126 = true := by
  decide +kernel

private theorem checked4312 :
    check logs polys 86126 (fourier 86126) ends4312 86488 = true := by
  decide +kernel

private theorem checked4320 :
    check logs polys 86488 (fourier 86488) ends4320 86846 = true := by
  decide +kernel

private theorem checked4328 :
    check logs polys 86846 (fourier 86846) ends4328 87201 = true := by
  decide +kernel

private theorem checked4336 :
    check logs polys 87201 (fourier 87201) ends4336 87877 = true := by
  decide +kernel

private theorem checked4344 :
    check logs polys 87877 (fourier 87877) ends4344 91356 = true := by
  decide +kernel

private theorem checked4352 :
    check logs polys 91356 (fourier 91356) ends4352 107415 = true := by
  decide +kernel

private theorem checked4360 :
    check logs polys 107415 (fourier 107415) ends4360 199599 = true := by
  decide +kernel

private theorem checked4368 :
    check logs polys 199599 (fourier 199599) ends4368 524288 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `82794` and `524288`. -/
public def panels32 : Panels 82794 524288 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends4232 checked4232)
            (Panels.block ends4240 checked4240))
          (Panels.join
            (Panels.block ends4248 checked4248)
            (Panels.block ends4256 checked4256)))
        (Panels.join
          (Panels.join
            (Panels.block ends4264 checked4264)
            (Panels.block ends4272 checked4272))
          (Panels.join
            (Panels.block ends4280 checked4280)
            (Panels.join
              (Panels.block ends4288 checked4288)
              (Panels.block ends4296 checked4296)))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends4304 checked4304)
            (Panels.block ends4312 checked4312))
          (Panels.join
            (Panels.block ends4320 checked4320)
            (Panels.block ends4328 checked4328)))
        (Panels.join
          (Panels.join
            (Panels.block ends4336 checked4336)
            (Panels.block ends4344 checked4344))
          (Panels.join
            (Panels.block ends4352 checked4352)
            (Panels.join
              (Panels.block ends4360 checked4360)
              (Panels.block ends4368 checked4368))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
