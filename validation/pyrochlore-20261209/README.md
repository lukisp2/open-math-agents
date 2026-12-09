# Independent development checks

These scripts accompany the capacity-two certificate on this fork. They are
not required by the submitted three-file physics contract and are not part
of its trusted computation. Their purpose is to make the additional checks
reported in the certificate README reproducible.

Run from this directory using Python with NumPy, mpmath and SymPy installed:

```
python test_vacancy.py
python test_physical.py
python test_integer.py
python test_coupling.py
python test_pair_recoupling.py
```

The integer and coupling tests import the certificate from this checkout.
The vacancy enumeration and full-wavefunction test use independent code.
Symbolic pair recoupling uses independent SymPy Clebsch-Gordan coefficients.
The physical wavefunction check is numerical; the graph enumeration and
integer comparisons use exact rational/integer arithmetic. These tests do
not substitute for the mathematical argument or maintainer review.
