# Converse in terms of average bit error

Let a uniform $k$-bit message, $k\ge1$, be
transmitted and decoded. Write $p_y$ for the law of the finite observation, $K_y$ for the
posterior message law and $d(y)$ for the decoded word. Random decisions can be included in the
observation. Let $e$ count incorrect bits in expectation divided by $k$. Then the mutual
information between message and observation is at least $k(\log 2-h(e))$ nats, where $h$ is
binary entropy in nats. No independence between decoded bits is assumed.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §19.6, Theorem 19.21 and its proof, pp. 390–391, for the information lower bound before maximizing over channel inputs. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
