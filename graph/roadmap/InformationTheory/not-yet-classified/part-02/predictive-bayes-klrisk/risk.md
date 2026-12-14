# Predictive KL risk in bits

Average the extended KL loss $D(W(\theta)\Vert Q(h))/\log 2$
with respect to the actual law of $(\theta,h)$. Thus an impossible prediction may incur infinite
loss, whereas a null parameter–history pair contributes zero.

## Sources

- Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication version of August 16, 2024, §32.1.1, Lemma 32.2, pp. 605–606, for the i.i.d. predictive objective. This definition uses a general finite history law.
