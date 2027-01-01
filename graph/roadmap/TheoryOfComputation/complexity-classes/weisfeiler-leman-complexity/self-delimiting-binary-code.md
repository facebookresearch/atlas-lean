# Self-delimiting binary code of a natural number

For a natural number $n$, let $\ell$ be the number of its binary digits and let $b_0,b_1,\dots,b_{\ell-1}$ be these digits from the least significant to the most significant, so that $n=\sum_{i<\ell}b_i2^i$. For $n=0$ there are no digits and $\ell=0$; for $n>0$ the last digit $b_{\ell-1}$ is $1$. The code of $n$ is the bit word

$$1^{\ell}\,0\,b_0b_1\cdots b_{\ell-1},$$

that is, $\ell$ ones, then a zero, then the digits from the least significant to the most significant. For example, $0$ is coded by the single bit $0$, and $6$, whose digits from the least significant are $0,1,1$, by $1110011$.

## Sources

- [The number code `integerCode`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VariableWL.lean#L101-L102), whose digits are Lean's `Nat.bits`, least significant first, in the challenge statement of the openai/math formal development.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
