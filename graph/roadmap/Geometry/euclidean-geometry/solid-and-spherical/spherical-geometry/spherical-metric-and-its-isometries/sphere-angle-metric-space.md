# Sphere Angle Metric Space

The angle metric on the unit sphere of a real inner product space: the distance between `x`
and `y` is the angle `InnerProductGeometry.angle x y ∈ [0, π]`. This is a definition, not an
instance; the instance on `Metric.sphere (0 : E) 1` is the chord distance induced from `E`. Its
uniformity, topology and bornology are those of the sphere, definitionally
(`MetricSpace.replaceUniformity`, `MetricSpace.replaceBornology`, by the chord bounds
`norm_sub_le_angle` and `angle_le_mul_norm_sub`).
