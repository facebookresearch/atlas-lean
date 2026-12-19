# One forced cycle of Magic simulates one nonhalting instruction

Start a computational step in the two-player Magic construction of Churchill, Biderman and Herrick, with the permanents of their Table 1 and the controller programmed as in Table 2. Suppose the current state and scanned symbol of Rogozhin's two-state, eighteen-symbol machine specify a nonhalting instruction. Neither player chooses the instruction or its result. At the next read, the tokens encode the tape after the prescribed write and head move, and the active controller encodes the prescribed next state. The cycle takes four turns of each player if the state stays the same and three if it changes.

**Proof sketch (Churchill, Biderman and Herrick, §§3–4).** Wild Evocation makes Alice cast the only card in her hand. On the first turn that card is Infest: its temporary reduction in toughness kills the token at the head. For an ordinary cell, exactly one of Bob's active controller creatures responds. When that creature is Xathrid Necromancer, its ability requires the dying creature to be one Bob controls; the token at the head meets this condition. Artificial Evolution and Glamerdye have changed the creature types and colors in the text of Rotlung Reanimator and Xathrid Necromancer. The new token's type writes the new symbol; white calls for a move left and green for a move right. For example, in state A an Aetherborn produces a white Sliver: read symbol 1, write symbol 18, move left, stay in A.

Illusory Gains gives Alice control of the new token. It is the only legal target for Cleansing Beam. With Vigor, the spell adds two $+1/+1$ counters to the tape tokens of its color; Soul Snuffers later puts a $-1/-1$ counter on every creature. Thus sizes increase by one on the side the head leaves and decrease by one on the side it approaches. At an end marker, the extra triggers replace the marker one cell farther out and cause a black Cephalid to die, triggering the instruction for a blank cell.

A state-changing instruction creates the new token tapped. When it untaps, Mesmeric Orb and Wheel of Sun and Moon send Coalition Victory to the bottom of Alice's library instead of her drawing it. With Coalition Victory omitted from this cycle, the opposite controller set is phased in at the next read. When Alice casts all four spells, the same set is active again.

## Depends on

- [Forced play in two-player Magic](magic-forced-play-outcomes.md)
- [Token encoding of the tape and controller](magic-tape-and-state-encoding.md)

## Proof depends on

None.

## Sources

- A. Churchill, S. Biderman and A. Herrick, [“Magic: The Gathering Is Turing Complete”](https://doi.org/10.4230/LIPIcs.FUN.2021.9), *FUN 2021*, LIPIcs 157 (2020), article 9, §§3.2–3.4 and 4.1–4.5, Appendix B, Tables 1–2. The state-A example is in §§3.2 and 4.4.
