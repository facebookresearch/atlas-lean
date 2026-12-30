# Domain model tests

Each test file mirrors the path of the model it tests in
[`Domains`](../../Domains/README.md): `DomainsTest/Transport/Accessibility.lean`
tests `Domains/Transport/Accessibility.lean`.

```sh
lake build DomainsTest.Transport.Accessibility   # one test and its model
lake build Domains DomainsTest                   # every model and test
```
