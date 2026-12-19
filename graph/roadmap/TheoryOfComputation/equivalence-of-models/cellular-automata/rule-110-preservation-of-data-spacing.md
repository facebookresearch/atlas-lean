# Preservation of data spacing in Rule 110 crossings

Consider the $C_2$ and $\overline E$ [gliders and measurements](rule-110-glider-packets.md) of Cook's construction. Put finitely many $C_2$ gliders in a row, with each successive over distance equal to $2$ modulo $4$, and finitely many approaching $\overline E$ gliders with each successive over distance equal to $3$ modulo $4$. Align the first $\overline E$ at over distance $3$ from the first $C_2$ it crosses. Assume sufficient absolute separation that distinct crossing reactions do not overlap: adjacent $C_2$ gliders are no closer than $C_2\;6\;C_2$, and approaching $\overline E$ gliders have ether between them, as in Section 4.2.

Every ensuing $C_2$–$\overline E$ reaction is then the crossing reaction of Figure 9. After one family has crossed the other, the relative spacings within each family are exactly those it had before crossing, not just equal modulo $4$. In particular the spacing-encoded data is preserved. The claim concerns these aligned and separated crossing reactions, not arbitrary collisions of the two glider types.

## Depends on

- [Glider packets for the Rule 110 simulation](rule-110-glider-packets.md)

## Proof depends on

None.

## Sources

- M. Cook, "Universality in elementary cellular automata", *Complex Systems* **15**(1) (2004), 1–40, [published journal text](https://wpmedia.wolfram.com/sites/13/2018/02/15-1-1.pdf), Section 3.2.3, Figures 9–10 and pp. 17–20: identical crossings give identical displacement to each member of a family, preserving its absolute relative spacings. Section 4.2, pp. 28–29, supplies the non-overlap and phase conditions used here.
