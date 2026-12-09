# p133775: exact finite affinity certificate

Run from this directory after installing `requirements.txt`:

```sh
python arb_certificate.py
python outer_bound.py
```

The full derivation and limitations are in [../DERIVATION.md](../DERIVATION.md). The error rate is p=5351/40000; n=256. This case uses 80 polynomial iterations and a row cap of 96. All weights are exact integers, and their SHA256 is checked. `CE_lower_enclosure` encloses a computed lower-bound expression, not the true Eve affinity.

For the independent small-n floating audit, install `audit/requirements.txt` and run `python audit/arb_validate.py`. These checks compare the polynomial lower expression, factor SVD, and full tensor model; they are regression tests, not a proof of the complete security reduction.
