# Centered lift from the modular quotient

For monic `f : ℤ[X]`, lift each coefficient of
the remainder modulo `f.map (Int.castRingHom (ZMod q))` with `ZMod.valMinAbs`, then take its class
in `ℤ[X]/(f)`. For `q > 0` the lifts lie in `(-q/2, q/2]` (the even-modulus tie goes to `q/2`);
for `q = 0` each coefficient lifts to itself.
