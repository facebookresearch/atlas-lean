# Post’s normal-system reduction for nonempty dominoes

Post starts with an initial nonempty binary word and finitely many rules $\alpha P\mapsto P\beta$, where $\alpha$ and $\beta$ are specified nonempty binary words and $P$ stands for an arbitrary, possibly empty, word. The reachability question is whether these rules produce a given nonempty target word from the initial word in finitely many steps, possibly none.

The proof to break down has two parts: the undecidability of this normal-system reachability problem, and Post’s effective transformation of a system and target into binary dominoes with **both** words nonempty. For the transformation, identify the intermediate word equation and its prefix-length conditions, the use of reversal and a fresh marker to remove those conditions, and the final encoding back into two letters. Its correctness must account for both directions: reachability of the target and existence of a nonempty matching sequence of dominoes.

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Instances with nonempty words](../../post-correspondence-problem/nonempty-words.md)

## Proof depends on

None.

## Sources

- E. L. Post, “A variant of a recursively unsolvable problem”, *Bulletin of the American Mathematical Society* 52 (1946), pp. 264–268: [original paper](https://doi.org/10.1090/S0002-9904-1946-08555-9), pp. 264–265 and footnotes 2–3 for normal systems, pp. 265–268, equations (2)–(10), for the reduction.
