# Alpha spending rejects nothing when all p-values equal one

Let $f$ be an alpha-spending
function for level $\alpha < 1$ ($f(0) = 0$, $f$ nondecreasing on $[0, 1]$, $f(1) \le \alpha$), and
let the information times $\tau : \mathbb{N} \to \mathbb{R}$ form a nondecreasing sequence with
$\tau_0 = 0$ and $\tau_K \le 1$; look $k$ ($k < K$) is tested at the nominal level
$c_k = f(\tau_{k+1}) - f(\tau_k)$. Then with every p-value equal to $1$, no look $k < K$ rejects.
