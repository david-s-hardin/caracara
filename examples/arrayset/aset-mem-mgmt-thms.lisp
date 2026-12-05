;; Copyright (C) 2022-2026 David S. Hardin
;;
;; License: (An MIT/X11-style license)
;;
;;   Permission is hereby granted, free of charge, to any person obtaining a
;;   copy of this software and associated documentation files (the "Software"),
;;   to deal in the Software without restriction, including without limitation
;;   the rights to use, copy, modify, merge, publish, distribute, sublicense,
;;   and/or sell copies of the Software, and to permit persons to whom the
;;   Software is furnished to do so, subject to the following conditions:
;;
;;   The above copyright notice and this permission notice shall be included in
;;   all copies or substantial portions of the Software.
;;
;;   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
;;   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
;;   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
;;   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
;;   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
;;   FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
;;   DEALINGS IN THE SOFTWARE.

(in-package "RTL")

(include-book "aset-thms")


(SET-IGNORE-OK T)

;; Unfortunately, conflicts exist between arithmetic-5 and RTL that can 
;; severely slow down some proofs.  Much of this can be avoided by
;; disabling the following lemmas:

(in-theory
 #!acl2(disable |(mod (+ x y) z) where (<= 0 z)| |(mod (+ x (- (mod a b))) y)|
                |(mod (mod x y) z)| |(mod (+ x (mod a b)) y)| mod-cancel-*-const
                cancel-mod-+ reduce-additive-constant-< ash-to-floor |(floor x 2)|
                |(equal x (if a b c))| |(equal (if a b c) x)| |(logior 1 x)|
                mod-theorem-one-b |(mod (- x) y)| <<-trichotomy <<-asymmetric
                simplify-products-gather-exponents-< <<-transitive))


(in-theory
 #!acl2(disable |(mod (+ x y) z) where (<= 0 z)| |(mod (+ x (- (mod a b))) y)|
                |(mod (mod x y) z)| |(mod (+ x (mod a b)) y)| mod-cancel-*-const
                cancel-mod-+ reduce-additive-constant-< ash-to-floor |(floor x 2)|
                |(equal x (if a b c))| |(equal (if a b c) x)| |(logior 1 x)|
                mod-theorem-one-b |(mod (- x) y)|))


(defthm aset_transfer-0-avals-unaffected--thm
  (= (ag 'avals (aset_transfer 0 aset)) (ag 'avals aset))
  :hints (("Goal" :in-theory (e/d (aset_transfer free_head used_head) ()))))

(defthm aset_transfer-1-avals-unaffected--thm
  (= (ag 'avals (aset_transfer 1 aset)) (ag 'avals aset))
  :hints (("Goal" :in-theory (e/d (aset_transfer free_head used_head) ()))))


(defthmd aset_transfer-0-aset--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset)
        (not (= (free_head aset) (ag 'free_lst aset)))
        (< (ag 'used_lst aset) (arr_sz)))
   (equal (aset_transfer 0 aset)
          (as 'anext
              (as (free_head aset)
                  (used_head aset)
                  (as (ag 'used_lst aset)
                      (free_head aset)
                      (as (ag 'free_lst aset)
                          (ag (free_head aset)
                              (ag 'anext aset))
                          (ag 'anext aset))))
              aset)))
  :hints (("Goal" :in-theory (e/d (aset_transfer used_head free_head) ()))))


(defthmd aset_transfer-0-free-len-eq-1-aset--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset)
        (= (free_head aset) (ag 'free_lst aset))
        (< (ag 'used_lst aset) (ARR_SZ)))
   (equal (aset_transfer 0 aset)
          (as 'anext
              (as (free_head aset)
                  (used_head aset)
                  (as (ag 'used_lst aset)
                      (free_head aset)
                      (ag 'anext aset)))
              (as 'free_lst
                  (ARR_SZ)
                  aset))))
  :hints (("Goal" :in-theory (e/d (aset_transfer free_head used_head) ()))))


(defthm aset_transfer-0-used_head-gets-free_head--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset))
   (equal (used_head (aset_transfer 0 aset))
          (free_head aset)))
  :hints (("Goal" :in-theory (e/d (aset_transfer free_head used_head) ()))))


(defthm aset_transfer-0-free-len-gt-1-free_head--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset)
        (not (= (free_head aset) (ag 'free_lst aset))))
   (equal (free_head (aset_transfer 0 aset))
          (ag (free_head aset)
              (ag 'anext aset))))
  :hints (("Goal" :in-theory (e/d (aset_transfer free_head used_head) ()))))


(defthm aset_transfer-0-len-gt-1-free_lst--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset)
        (not (= (free_head aset) (ag 'free_lst aset))))
   (equal (ag 'free_lst
              (aset_transfer 0 aset))
          (ag 'free_lst aset)))
  :hints (("Goal" :in-theory (e/d (aset_transfer) ()))))


(defthm aset_transfer-0-free-len-eq-1-free_head--thm
  (implies
   (and (asetp aset)
        (= (free_head aset) (ag 'free_lst aset)))
   (= (free_head (aset_transfer 0 aset))
      (ARR_SZ)))
  :hints (("Goal" :in-theory (e/d (aset_transfer free_head used_head) ()))))


(defthm aset_transfer-0-free-len-eq-1-free_lst--thm
  (implies
   (and (asetp aset)
	(aset-free-to-used-preconditionp aset)
        (= (free_head aset) (ag 'free_lst aset)))
   (= (ag 'free_lst
          (aset_transfer 0 aset))
      (ARR_SZ)))
  :hints (("Goal" :in-theory (e/d (aset_transfer) ()))))


(defthm aset_transfer-0-used_lst--thm
  (implies
   (and (asetp aset)
        (< (ag 'used_lst aset) (ARR_SZ)))
   (= (ag 'used_lst
          (aset_transfer 0 aset))
      (ag 'used_lst aset)))
  :hints (("Goal" :in-theory (e/d (aset_transfer) ()))))


(defthmd aset_transfer-1-aset--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (not (= (used_head aset) (ag 'used_lst aset)))
        (< (ag 'free_lst aset) (ARR_SZ)))
   (equal (aset_transfer 1 aset)
          (as 'anext
              (as (used_head aset)
                  (free_head aset)
                  (as (ag 'free_lst aset)
                      (used_head aset)
                      (as (ag 'used_lst aset)
                          (ag (used_head aset)
                              (ag 'anext aset))
                          (ag 'anext aset))))
              aset)))
  :hints (("Goal" :in-theory (e/d (aset_transfer free_head used_head) ()))))


(defthmd aset_transfer-1-used-len-eq-1-aset--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (= (used_head aset) (ag 'used_lst aset))
        (< (ag 'free_lst aset) (ARR_SZ)))
   (equal (aset_transfer 1 aset)
          (as 'anext
              (as (used_head aset)
                  (free_head aset)
                  (as (ag 'free_lst aset)
                      (used_head aset)
                      (ag 'anext aset)))
              (as 'used_lst
                  (ARR_SZ)
                  aset))))
  :hints (("Goal" :in-theory (e/d (aset_transfer free_head used_head) ()))))


(defthm aset_transfer-1-free_head-gets-used_head--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset))
   (equal (free_head (aset_transfer 1 aset))
          (used_head aset)))
  :hints (("Goal" :in-theory (e/d (aset_transfer free_head used_head) ()))))


(defthm aset_transfer-1-len-gt-1-used_head--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (not (= (used_head aset) (ag 'used_lst aset))))
   (equal (used_head (aset_transfer 1 aset))
          (ag (used_head aset)
              (ag 'anext aset))))
  :hints (("Goal" :in-theory (e/d (aset_transfer free_head used_head) ()))))


(defthm aset_transfer-1-len-gt-1-used_lst--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (not (= (used_head aset) (ag 'used_lst aset))))
   (equal (ag 'used_lst
              (aset_transfer 1 aset))
          (ag 'used_lst aset)))
  :hints (("Goal" :in-theory (e/d (aset_transfer) ()))))


(defthm aset_transfer-1-0-used-len-eq-1-used_head--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (= (used_head aset) (ag 'used_lst aset)))
   (= (used_head (aset_transfer 1 aset))
      (ARR_SZ)))
  :hints (("Goal" :in-theory (e/d (aset_transfer free_head used_head) ()))))


(defthm aset_transfer-1-used-len-eq-1-used_lst--thm
  (implies
   (and (asetp aset)
	(aset-used-to-free-preconditionp aset)
        (= (used_head aset) (ag 'used_lst aset)))
   (= (ag 'used_lst
          (aset_transfer 1 aset))
      (ARR_SZ)))
  :hints (("Goal" :in-theory (e/d (aset_transfer) ()))))


(defthm aset_transfer-1-free_lst--thm
  (implies
   (and (asetp aset)
        (< (ag 'free_lst aset) (ARR_SZ)))
   (= (ag 'free_lst
          (aset_transfer 1 aset))
      (ag 'free_lst aset)))
  :hints (("Goal" :in-theory (e/d (aset_transfer) ()))))
