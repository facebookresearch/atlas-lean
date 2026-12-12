# The polylogarithmic symbol-access condition

Fix an input alphabet $X$ and a source $M$ over $X$, with tape alphabet $A$, $r$ read-only heads and symbol oracle $\mathrm{sensor}$. The *tags* of $M$ are the $r+1$ values $\ast,1,\dots,r$, and the *tag number* $\mathrm{code}(h)\in\mathbb N$ of a tag $h$ is its index under a fixed enumeration of that finite set.

**The accessor and its arguments.** An *accessor* for $M$ is a machine $\mathcal A$ with input alphabet $X$, outputs in $A$, and four binary argument words, indexed by $\mathrm{cap}$, $\mathrm{tag}$, $\mathrm{minus}$ and $\mathrm{magnitude}$. For a cap $T\in\mathbb N$, a tag $h$ and a position $i\in\mathbb Z$, the accessor is run on the public word $x$ with the arguments $T$ on $\mathrm{cap}$, $\mathrm{code}(h)$ on $\mathrm{tag}$, $1$ on $\mathrm{minus}$ when $i<0$ and $0$ otherwise, and $|i|$ on $\mathrm{magnitude}$. Each of these four numbers is written as its sequence of binary digits, least significant digit first, so that the number $0$ is written as the empty word.

**The access condition.** Let $p$ and $q$ be real numbers, let $x$ be a word over $X$ and let $T\in\mathbb N$. The accessor $\mathcal A$ *meets the access condition at $(x,T)$ with parameters $p,q$* when for every tag $h$ of $M$ and every position $i\in\mathbb Z$ with $-T\le i\le T$ there is a natural number $s$ with

$$s\le p\,\bigl(\log_2(T+2)\bigr)^{q}$$

such that $\mathcal A$, run on the public word $x$ with the four arguments above for $T$, $h$ and $i$, reaches the symbol $\mathrm{sensor}(x,h,i)$ within $s$ work bits. The bound is on the work bits of one such call; nothing bounds how many steps a call takes. The cap $T$ bounds the positions the condition speaks about and is itself an argument of the accessor, while the symbol oracle $\mathrm{sensor}$ does not depend on it.

## Depends on

- [The one-writable-tape source machine and its outcome](one-writable-tape-source-machine.md)
- [Multitape machines with endmarked read-only inputs](read-only-input-multitape-machines.md)
- [Work-bit windows and space-bounded runs](work-bit-windows-and-space-bounded-runs.md)

## Proof depends on

None.

## Sources

- OpenAI, [the tag enumeration and the binary arguments](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L209-L214), [the accessor's argument words](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L223-L236), [the base-two logarithm of the cap](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L238-L241) and [the access condition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OneTapeSpace.lean#L243-L250), in `lean/ComparatorChallenges/OneTapeSpace.lean` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
