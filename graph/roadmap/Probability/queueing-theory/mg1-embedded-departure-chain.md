# The embedded Markov chain of the M/G/1 queue

Consider a work-conserving FIFO queue
at departure epochs, starting with $i_0$ customers. In the embedded model the counts $A_n$ of
arrivals during successive services are independent. Each has the Poisson law of mean
$\lambda t$ mixed over the service duration $t$ with law $B$ on $[0,\infty)$. Include the
arrival starting the next service when the server is idle. The post-departure counts satisfy
$L_{n+1}=\max(L_n-1,0)+A_n$ and form a homogeneous Markov chain given their full history.
Writing $d=\max(i-1,0)$, the probability of going from $i$ to $j\lt d$ is zero. For $j\ge d$ it
is the integral against $B$ of the Poisson mass at $j-d$ with mean $\lambda t$.

## Sources

- I. Adan and J. Resing, *Queueing Systems* (2015), [§7.2, pp. 62–63, departure recursion, transition matrix and (7.2)](https://www.win.tue.nl/~iadan/queueing.pdf#page=62). The notes give the embedded chain for Poisson arrivals and use a service density in (7.2). Here the embedded count law is an input; the result allows atoms in $B$ and any fixed initial count without a stationarity assumption. Adan and Resing assume $\lambda > 0$ so service can resume from an empty system; the statement for any arrival rate $\lambda \ge 0$ is proved here.
