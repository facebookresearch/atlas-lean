# Bounded rotor-path check for unicycles

From each vertex, following the initial
rotors must reach the chip in strictly fewer steps than there are vertices. This test inspects
the rotor configuration itself; it does not simulate the rotor-router orbit.

## Sources

- Holroyd et al., [§3, p. 12, unicycle definition](https://arxiv.org/pdf/0801.3306v4#page=12); the bound uses distinct vertices before the first hit.
