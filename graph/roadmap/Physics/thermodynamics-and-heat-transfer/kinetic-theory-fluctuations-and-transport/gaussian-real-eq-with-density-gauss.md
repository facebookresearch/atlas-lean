# Gaussian Real eq with Density gauss

For `D > 0` and `t > 0`,
`gaussianReal 0 (2 * D * t) = volume.withDensity (fun x => ofReal (gauss 1 D x t))`.
Here `ofReal` takes values in the extended nonnegative reals. This is the probability law
with canonical Fick density `exp(-x²/(4Dt))/sqrt(4πDt)`.
