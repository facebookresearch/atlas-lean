# How height changes move the loaded center of mass

Moving a payload and moving the coordinate origin are different operations. A single signed-moment calculation handles both without treating a change of coordinates as movement of the vessel.

Fix a loading record $R$ with a hull of mass $M_h>0$ at height $z_h$ and payloads $(m_i,z_i)$ for $1\le i\le n$, with $n\ge 0$ and $m_i\ge 0$. Use $M(R)$ and $S(R)$ for its final mass and first moment. For **any real** offsets $\delta_h,\delta_1,\ldots,\delta_n$, let $R'$ keep the same masses and entry order and replace the heights by $z_h+\delta_h$ and $z_i+\delta_i$. In either record use a Cartesian frame with origin on its datum plane and third unit axis $\hat k$ normal to that plane and pointing up when the hull is upright and level. Let $Z$ denote the third coordinate of the mass-weighted center of the components, whose third coordinates are their recorded heights. Their two horizontal coordinates may be arbitrary. Then $M(R')=M(R)>0$ and

$$
M(R)\bigl(Z(R')-Z(R)\bigr)=S(R')-S(R)=M_h\delta_h+\sum_{i=1}^n m_i\delta_i.
$$

## Why it works

Use the prefix invariant at $k=n$ in both records. Subtraction cancels the original mass-height products, leaving just mass times offset for each component. The third coordinate of the [centre of mass](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-symmetry-and-vibrational-modes/centre-of-mass.md) is the sum of these components' mass-height products divided by their total mass. Hence $Z=S/M$ for each record, with the same positive denominator. No gravitational or flotation law enters this identity.

## One payload moves; the datum stays fixed

Choose an index $1\le j\le n$; let $\delta_j=d$ and all other offsets, including the hull's, be zero. The center shifts by $m_j d/M(R)$. A zero-mass entry or a zero displacement produces no shift. For a 0.80 kg payload moved up by 8 cm in a 3.20 kg system, the moment increases by 6.40 kg·cm and the center rises by 2 cm.

## The datum moves; no payload moves

Measuring all heights from a parallel plane $c$ higher means **every** offset is $-c$, including the hull's. Thus $S(R')=S(R)-cM(R)$ and $Z(R')=Z(R)-c$. For the two loaded toy-ferry records, changing from the bottom to a plane 4 cm higher changes moments of 11.20 and 17.60 kg·cm to −1.60 and 4.80 kg·cm. The corresponding heights become −0.50 and 1.50 cm: the physical difference is still 2 cm.

## Depends on

- [Total mass and first vertical moment of a loading record](loading-record-mass-and-moment.md)
- [Centre of mass](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-symmetry-and-vibrational-modes/centre-of-mass.md)

## Proof depends on

- [Total mass and first vertical moment of a loading record](loading-record-mass-and-moment.md)
- [What the loading fold has counted after each entry](loading-record-prefix-invariant.md)
- [Centre of mass](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-symmetry-and-vibrational-modes/centre-of-mass.md)

## Sources

- S. Ling, J. Sanny and W. Moebs, *University Physics Volume 1*, [§9.6, “Center of Mass,” Eqs. (9.19), (9.29) and (9.32)](https://openstax.org/books/university-physics-volume-1/pages/9-6-center-of-mass). Subtract the two vertical-coordinate formulas at fixed masses. The one-entry move and the common change of origin are substitutions into that difference, not separate empirical laws.
