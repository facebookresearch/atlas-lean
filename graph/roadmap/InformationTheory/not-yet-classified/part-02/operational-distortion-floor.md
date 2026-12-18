# At the distortion floor a full-support source needs a separate message for every word

Suppose a correct symbol costs $b$, every incorrect one costs at least $b+\delta$ with
$\delta>0$, and every length-$n$ word has probability at least $m>0$. For a deterministic
code on $M$ messages, expected total excess above $nb$ is at least
$m\delta\max\{|A|^n-M,0\}$. Zero excess is attainable exactly when $M\ge|A|^n$.
The source need not be memoryless, and no positivity assumption on $b$ is needed.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part V, Exercise V.5, p. 546, asks for the operational rate at the minimum distortion and its right limit for a full-support iid source. The finite-block gap bound and exact code size are proved here; no right-limit formula is asserted. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
