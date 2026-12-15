"""Effect checks for the untrusted search; Lean independently checks its output."""

import unittest
from math import gcd, prod

from generate_compressed_certificates import basis
from small_unit_search import DiscreteLog, UnitCoordinates, lattice_basis, small_words


class SmallUnitSearchTests(unittest.TestCase):
    def test_discrete_logs_reconstruct_powers_and_reject_other_cosets(self):
        for modulus, generator, order in [(27, 2, 18), (128, 5, 32)]:
            log = DiscreteLog(modulus, generator, order)
            for exponent in range(order):
                self.assertEqual(log(pow(generator, exponent, modulus)), exponent)
        log = DiscreteLog(9, 4, 3)
        self.assertEqual(log(4), 1)
        with self.assertRaises(ValueError):
            log(2)

    def test_diagonal_surjectivity_does_not_generate_product(self):
        diagonal, _, _ = lattice_basis([2, 2], [[1, 1]])
        full, columns, expressions = lattice_basis([2, 2], [[1, 1], [1, 0]])
        self.assertEqual(diagonal, 2)
        self.assertEqual(full, 1)
        for column, expression in zip(columns, expressions, strict=True):
            reconstructed = [(expression[0] + expression[1]) % 2, expression[0] % 2]
            self.assertEqual([c % 2 for c in column], reconstructed)

    def test_sign_coordinate_changes_power_of_two_word(self):
        coordinates = UnitCoordinates(32)
        self.assertEqual(coordinates(5), [0, 1])
        self.assertEqual(coordinates(27), [1, 1])
        positive, negative = small_words(32, (5, 27))
        self.assertNotEqual(positive, negative)
        self.assertEqual(prod(pow(g, e, 32) for g, e in positive) % 32, 5)
        self.assertEqual(prod(pow(g, e, 32) for g, e in negative) % 32, 27)

    def test_cutoff_changes_whether_full_basis_can_be_expressed(self):
        with self.assertRaises(ValueError):
            small_words(8, (7, 5), cutoff=5)
        words = small_words(8, (7, 5), cutoff=6)
        self.assertEqual([prod(pow(g, e, 8) for g, e in w) % 8 for w in words], [7, 5])

    def test_words_reach_isolated_crt_generators(self):
        for q in [
            2,
            4,
            8,
            15,
            24,
            151,
            512,
            513,
            520,
            8192,
            8193,
            150240,
            150241,
            150242,
            150528,
        ]:
            c = basis(q)
            words = small_words(q, c.generators)
            for target, word in zip(c.generators, words, strict=True):
                self.assertEqual(prod(pow(g, e, q) for g, e in word) % q, target % q)
                self.assertTrue(all(0 < g < 70 and gcd(g, q) == 1 for g, _ in word))


if __name__ == "__main__":
    unittest.main()
