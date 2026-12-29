/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

`Square`, `Circle` and `Packing` are copied word for word from Formal Conjectures
(google-deepmind/formal-conjectures, FormalConjectures/Wikipedia/SquarePacking.lean,
commit d4399c9755950c03b62b547218037120d8d73865). The other shapes were added by
Packing Arena on the same model.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Tactic

@[expose] public section

open scoped NNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

/--
A square of a particular side length as a subset of the Euclidean plane.
Not including border, so that squares that touch at the border are disjoint,
but a square internal to another shape is a subset of that shape.
-/
def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

/-- An X-pentomino, a cross around the origin, the square of side `3 * side` minus a square of side `side`
at each of its corners, without its border: five squares of side `side`. -/
def XPentomino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | |p 0| < 3 * side / 2 ∧ |p 1| < 3 * side / 2 ∧ (|p 0| < side / 2 ∨ |p 1| < side / 2)}

/-- A T-tetromino, the X-pentomino minus its upper square, without its border: four squares of
side `side`. -/
def TTetromino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | p ∈ XPentomino side ∧ p 1 < side / 2}

/--
A structure representing a packing of `n` isometric embeddings
of a set `s` inside a (presumably larger) set `S`.
-/
structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  /-- The isometric equivalences
  that represent the transformations of the base shape to their locations in the packing. -/
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  /-- The images of the embeddings are pairwise disjoint -/
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  /-- The images of the embeddings are all inside the larger set `S` -/
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

/-! Both pieces contain a 3 × 1 bar; its two diagonals already need a square of side 2√2. -/

theorem key {a b c d m : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1) (h3 : a * c + b * d = 0)
    (e1 : |3 * a + c| ≤ m) (e2 : |3 * a - c| ≤ m) (e3 : |3 * b + d| ≤ m) (e4 : |3 * b - d| ≤ m) :
    8 ≤ m ^ 2 := by
  have hc : c ^ 2 = b ^ 2 := by
    have : c ^ 2 = c ^ 2 * (a ^ 2 + b ^ 2) := by rw [h1, mul_one]
    have k : (a * c) ^ 2 = (b * d) ^ 2 := by rw [show a * c = -(b * d) by linarith]; ring
    calc c ^ 2 = (a * c) ^ 2 + b ^ 2 * c ^ 2 := this.trans (by ring)
      _ = b ^ 2 * (c ^ 2 + d ^ 2) := by rw [k]; ring
      _ = b ^ 2 := by rw [h2, mul_one]
  have hd : d ^ 2 = a ^ 2 := by linarith
  have hm : 0 ≤ m := (abs_nonneg _).trans e1
  have s1 : (3 * a + c) ^ 2 ≤ m ^ 2 := sq_le_sq' (abs_le.1 e1).1 (abs_le.1 e1).2
  have s2 : (3 * a - c) ^ 2 ≤ m ^ 2 := sq_le_sq' (abs_le.1 e2).1 (abs_le.1 e2).2
  have s3 : (3 * b + d) ^ 2 ≤ m ^ 2 := sq_le_sq' (abs_le.1 e3).1 (abs_le.1 e3).2
  have s4 : (3 * b - d) ^ 2 ≤ m ^ 2 := sq_le_sq' (abs_le.1 e4).1 (abs_le.1 e4).2
  rcases le_total (b ^ 2) (a ^ 2) with h | h
  · -- 9a² + b² + 6|ac| ≥ 8 because |ac| = |a||b| ≥ b²
    have q : b ^ 2 ≤ |a * c| := by
      rw [← abs_of_nonneg (sq_nonneg b)]
      refine sq_le_sq.1 ?_
      rw [mul_pow, hc]; nlinarith [sq_nonneg b]
    rcases abs_cases (a * c) with ⟨h', _⟩ | ⟨h', _⟩ <;> nlinarith
  · have q : a ^ 2 ≤ |b * d| := by
      rw [← abs_of_nonneg (sq_nonneg a)]
      refine sq_le_sq.1 ?_
      rw [mul_pow, hd]; nlinarith [sq_nonneg a]
    rcases abs_cases (b * d) with ⟨h', _⟩ | ⟨h', _⟩ <;> nlinarith

theorem bar_le {s : ℝ} {S : Set ℝ²} (f : ℝ² ≃ᵢ ℝ²) (hf : f '' S ⊆ Square s)
    (hS : ∀ x y : ℝ, |x| < 3 / 2 → |y| < 1 / 2 → !₂[x, y] ∈ S) : 2 * √2 ≤ s := by
  set L := f.toRealAffineIsometryEquiv.linearIsometryEquiv with hL
  have hv : ∀ x, f x = L x + f 0 := fun x => by
    have h := f.toRealAffineIsometryEquiv.map_vadd (0 : ℝ²) x
    simpa only [IsometryEquiv.coeFn_toRealAffineIsometryEquiv, vadd_eq_add, add_zero] using h
  set u := L !₂[1, 0]
  set v := L !₂[0, 1]
  have hxy : ∀ x y : ℝ, L !₂[x, y] = x • u + y • v := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  have hu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h : ‖u‖ = ‖(!₂[1, 0] : ℝ²)‖ := L.norm_map _
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
    have h' := congrArg (· ^ 2) h
    simpa [Fin.sum_univ_two, Real.sq_sqrt, add_nonneg, sq_nonneg] using h'
  have hw : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h : ‖v‖ = ‖(!₂[0, 1] : ℝ²)‖ := L.norm_map _
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
    have h' := congrArg (· ^ 2) h
    simpa [Fin.sum_univ_two, Real.sq_sqrt, add_nonneg, sq_nonneg] using h'
  have huv : u 0 * v 0 + u 1 * v 1 = 0 := by
    have h : inner ℝ u v = inner ℝ (!₂[1, 0] : ℝ²) !₂[0, 1] := L.inner_map_map _ _
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h
    simp at h
    linarith
  have hs : ∀ t : ℝ, 0 < t → t < 1 → t * (2 * √2) ≤ s := by
    intro t t0 t1
    have mem : ∀ x y : ℝ, |x| < 3 / 2 → |y| < 1 / 2 →
        (0 < x * u 0 + y * v 0 + f 0 0 ∧ x * u 0 + y * v 0 + f 0 0 < s) ∧
        (0 < x * u 1 + y * v 1 + f 0 1 ∧ x * u 1 + y * v 1 + f 0 1 < s) := fun x y hx hy => by
      have h := hf (Set.mem_image_of_mem f (hS x y hx hy))
      rw [hv, hxy] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 h3 h4
      exact ⟨⟨h1, h2⟩, h3, h4⟩
    have p1 : |3 / 2 * t| < 3 / 2 := by rw [abs_of_pos (by positivity)]; linarith
    have p2 : |-(3 / 2 * t)| < 3 / 2 := by rwa [abs_neg]
    have p3 : |1 / 2 * t| < 1 / 2 := by rw [abs_of_pos (by positivity)]; linarith
    have p4 : |-(1 / 2 * t)| < 1 / 2 := by rwa [abs_neg]
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem _ _ p1 p3
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := mem _ _ p2 p4
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := mem _ _ p1 p4
    obtain ⟨⟨d1, d2⟩, d3, d4⟩ := mem _ _ p2 p3
    have hk := key (m := s / t) hu hw huv
      (by rw [abs_le, ← neg_div, div_le_iff₀ t0, le_div_iff₀ t0]; constructor <;> linarith)
      (by rw [abs_le, ← neg_div, div_le_iff₀ t0, le_div_iff₀ t0]; constructor <;> linarith)
      (by rw [abs_le, ← neg_div, div_le_iff₀ t0, le_div_iff₀ t0]; constructor <;> linarith)
      (by rw [abs_le, ← neg_div, div_le_iff₀ t0, le_div_iff₀ t0]; constructor <;> linarith)
    have s0 : 0 < s := a1.trans a2
    rw [mul_comm, ← le_div_iff₀ t0]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt two_pos.le]
    linarith
  by_contra h
  rw [not_le] at h
  have r : 0 < 2 * √2 := by positivity
  have s0 : 0 < s := (by positivity : 0 < 1 / 2 * (2 * √2)).trans_le (hs (1 / 2) (by norm_num) (by norm_num))
  have k := hs ((1 + s / (2 * √2)) / 2) (by positivity) (by have := (div_lt_one r).2 h; linarith)
  have e : (1 + s / (2 * √2)) / 2 * (2 * √2) = (2 * √2 + s) / 2 := by field_simp
  rw [e] at k
  linarith

/-- An eighth of a turn, then the centre goes to the centre of the square. -/
noncomputable def eighth : ℝ² ≃ᵢ ℝ² :=
  IsometryEquiv.mk' (fun p => !₂[(p 0 - p 1) / √2 + √2, (p 0 + p 1) / √2 + √2])
    (fun p => !₂[(p 0 + p 1) / √2 - 2, (p 1 - p 0) / √2])
    (fun p => by
      have h : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
      have h0 : √2 ≠ 0 := by positivity
      ext i
      have h2 : √2 ^ 2 = 2 := by rw [sq, h]
      have h3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, h2]
      fin_cases i <;> simp <;> field_simp <;> rw [h2, h3] <;> ring)
    (Isometry.of_dist_eq fun p q => by
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      congr 1
      simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
      have h : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      simp
      field_simp
      rw [h]
      ring)

theorem fits {S : Set ℝ²} (hS : ∀ p ∈ S, |p 0| + |p 1| < 2) :
    Nonempty (Packing 1 S (Square (2 * √2))) := by
  refine ⟨⟨fun _ => eighth, fun i j h => (h (Subsingleton.elim i j)).elim, ?_⟩⟩
  rintro _ _ ⟨p, hp, rfl⟩
  have h := hS p hp
  have r : 0 < √2 := by positivity
  have e : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have h1 := abs_lt.1 ((abs_sub (p 0) (p 1)).trans_lt h)
  have h2 := abs_lt.1 ((abs_add_le (p 0) (p 1)).trans_lt h)
  have k : ∀ x : ℝ, -2 < x → x < 2 → 0 < x / √2 + √2 ∧ x / √2 + √2 < 2 * √2 := fun x a b => by
    have a' : -√2 < x / √2 := by rw [lt_div_iff₀ r]; linarith
    have b' : x / √2 < √2 := by rw [div_lt_iff₀ r]; linarith
    constructor <;> linarith
  exact ⟨(k _ h1.1 h1.2).1, (k _ h1.1 h1.2).2, (k _ h2.1 h2.2).1, (k _ h2.1 h2.2).2⟩

theorem tinsqu_1_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 1 (TTetromino 1) (Square s))} (2 * √2) := by
  constructor
  · refine fits fun p hp => ?_
    obtain ⟨⟨h1, h2, h3⟩, _⟩ := hp
    rcases h3 with h | h <;> linarith
  · rintro s ⟨q⟩
    refine bar_le (q.embeddings 0) (q.inside 0) fun x y hx hy => ?_
    refine ⟨⟨?_, ?_, Or.inr ?_⟩, ?_⟩
    · simpa using hx
    · have : |y| < 3 / 2 := by linarith
      simpa using this
    · simpa using hy
    · simpa using (abs_lt.1 hy).2

end SquarePacking
