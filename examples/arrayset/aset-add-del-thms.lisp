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

(include-book "aset-mem-mgmt-thms")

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
                |(< 0 (* x y))| simplify-products-gather-exponents-< <<-transitive 
                acl2::default-less-than-2))

(in-theory (enable aset_add aset_del_head aset_del))


(defthmd aset_add-opener--thm
  (implies
   (and (asetp aset)
        (unsigned-byte-p 64 val)
        (aset-free-to-used-preconditionp aset))
   (= (aset_add val aset)
      (as 'avals
          (as (free_head aset)
              val
              (ag 'avals
                  (aset_transfer 0 aset)))
          (aset_transfer 0 aset))))
 :hints (("Goal" :in-theory (e/d (free_head aset_transfer) ()))))


(defthmd aset_del_head-opener--thm
  (= (aset_del_head aset)
     (aset_transfer 1 aset)))


;;++++++++++++++++++++

(defthm aset_add-used_head--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset))
   (= (used_head (aset_add val aset))
      (free_head aset))))


(defthm aset_add-val-at-used_head--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset)
        (unsigned-byte-p 64 val))
   (= (si (ag (used_head (aset_add val aset)) (ag 'avals (aset_add val aset))) 64)
      (si val 64)))
 :hints (("Goal" :in-theory (e/d (used_head free_head aset_transfer) ()))))


(defthm aset_add-used_lst--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset)
        (< (ag 'used_lst aset) (ARR_SZ)))
   (= (ag 'used_lst (aset_add val aset))
      (ag 'used_lst aset))))


(defthm aset_add-used_lst-eq-ARR_SZ--thm
  (implies
   (and (asetp aset)
        (= (ag 'used_lst aset) (ARR_SZ)))
   (= (ag 'used_lst (aset_add val aset))
      (used_head (aset_add val aset))))
 :hints (("Goal" :in-theory (e/d (aset_transfer used_head) ()))))


(defthm aset_add-free_head--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset)
        (not (= (free_head  aset) (ag 'free_lst aset))))
   (= (free_head (aset_add val aset))
      (ag (free_head aset) (ag 'anext aset)))))


(defthm aset_add-free_head-when-free_head-eq-free_lst--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset)
        (unsigned-byte-p 64 val)
        (= (free_head  aset) (ag 'free_lst aset)))
   (= (free_head (aset_add val aset))
      (ARR_SZ))))


(defthm aset_add-free_lst--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset)
        (not (= (free_head aset) (ag 'free_lst aset))))
   (= (ag 'free_lst (aset_add val aset))
      (ag 'free_lst aset))))


(defthm aset_add-free_lst-when-free_head-eq-free_lst--thm
  (implies
   (and (asetp aset)
        (aset-free-to-used-preconditionp aset)
        (unsigned-byte-p 64 val)
        (= (free_head  aset) (ag 'free_lst aset)))
   (= (ag 'free_lst (aset_add val aset))
      (ARR_SZ))))
 

;;;=+=+=+=+=+=+

(DEFTHMD BITS-AG-AG-FREE_LST-AG-AG-USED_LST-REWRITE--THM
  (IMPLIES
   (AND (ASETP ASET)
        (NOT (EQUAL (AG 'FREE_LST ASET)
                    (AG (AG 'FREE_LST ASET)
                            (AG 'ANEXT ASET)))))
   (= (BITS (AG (AG 'FREE_LST ASET)
                    (AS (AG (AG 'FREE_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET))
                        (AS (AG 'FREE_LST ASET)
                            (AG (AG (AG 'FREE_LST ASET)
                                    (AG 'ANEXT ASET))
                                (AG 'ANEXT ASET))
                            (AG 'ANEXT ASET))))
            63 0)
      (AG (AG (AG 'FREE_LST ASET)
                  (AG 'ANEXT ASET))
          (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:REWRITE AG-DIFF-AS)
  (:REWRITE AG-SAME-AS)
  :UP
  (:CLAIM (INTEGERP (AG (AG (AG 'FREE_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG 'ANEXT ASET))))
  (:CLAIM (<= 0
              (AG (AG (AG 'FREE_LST ASET)
                      (AG 'ANEXT ASET))
                  (AG 'ANEXT ASET))))
  (:CLAIM (< (AG (AG (AG 'FREE_LST ASET)
                     (AG 'ANEXT ASET))
                 (AG 'ANEXT ASET))
             (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :TOP :BASH))


(DEFTHMD BITS-AG-AG-FREE_LST-AG-AG-FREE_LST-REWRITE--THM
  (IMPLIES
   (AND (ASETP ASET)
        (NOT (EQUAL (AG 'FREE_LST ASET)
                    (AG (AG 'FREE_LST ASET)
                            (AG 'ANEXT ASET)))))
   (= (BITS (AG (AG 'FREE_LST ASET)
                    (AS (AG (AG 'FREE_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG (AG 'FREE_LST ASET)
                            (AG 'ANEXT ASET))
                        (AS (AG 'FREE_LST ASET)
                            (AG (AG (AG 'FREE_LST ASET)
                                    (AG 'ANEXT ASET))
                                (AG 'ANEXT ASET))
                            (AG 'ANEXT ASET))))
            63 0)
      (AG (AG (AG 'FREE_LST ASET)
                  (AG 'ANEXT ASET))
          (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:REWRITE AG-DIFF-AS)
  (:REWRITE AG-SAME-AS)
  :UP
  (:CLAIM (INTEGERP (AG (AG (AG 'FREE_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG 'ANEXT ASET))))
  (:CLAIM (<= 0
              (AG (AG (AG 'FREE_LST ASET)
                      (AG 'ANEXT ASET))
                  (AG 'ANEXT ASET))))
  (:CLAIM (< (AG (AG (AG 'FREE_LST ASET)
                     (AG 'ANEXT ASET))
                 (AG 'ANEXT ASET))
             (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :TOP :BASH))


;;??? aset-anext-list pre-use

;; =+=+=+=+=+=+=+=+=

(defthm aset_del_head-free_head--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset))
   (= (free_head (aset_del_head aset))
      (used_head aset))))

(defthm aset_del_head-free_lst--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (< (ag 'free_lst aset) (ARR_SZ)))
   (= (ag 'free_lst (aset_del_head aset))
      (ag 'free_lst aset)))
  :hints (("Goal" :cases ((not (= (used_head aset) (ag 'used_lst aset)))
                          (= (used_head aset) (ag 'used_lst aset))))
          ("Subgoal 2" :in-theory (e/d (aset_transfer-1-aset--thm) ()))
          ("Subgoal 1" :in-theory (e/d (aset_transfer-1-used-len-eq-1-aset--thm) ()))))


(defthm aset_del_head-used_head--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (not (= (used_head aset) (ag 'used_lst aset))))
   (= (used_head (aset_del_head aset))
      (ag (used_head aset) (ag 'anext aset)))))


(defthm aset_del_head-used_head-when-used_head-eq-used_lst--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (= (used_head  aset) (ag 'used_lst aset)))
   (= (used_head (aset_del_head aset))
      (ARR_SZ))))


(defthm aset_del_head-used_lst--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (not (= (used_head  aset) (ag 'used_lst aset))))
   (= (ag 'used_lst (aset_del_head aset))
      (ag 'used_lst aset))))

(defthm aset_del_head-used_lst-when-used_head-eq-used_lst--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (= (used_head  aset) (ag 'used_lst aset)))
   (= (ag 'used_lst (aset_del_head aset))
      (ARR_SZ))))


;;;=+=+=+=+=+=+

(DEFTHMD BITS-AG-AG-USED_LST-AG-AG-FREE_LST-REWRITE--THM
  (IMPLIES
   (AND (ASETP ASET)
        (NOT (EQUAL (AG 'USED_LST ASET)
                    (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET)))))
   (= (BITS (AG (AG 'USED_LST ASET)
                    (AS (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG (AG 'FREE_LST ASET)
                            (AG 'ANEXT ASET))
                        (AS (AG 'USED_LST ASET)
                            (AG (AG (AG 'USED_LST ASET)
                                    (AG 'ANEXT ASET))
                                (AG 'ANEXT ASET))
                            (AG 'ANEXT ASET))))
            63 0)
      (AG (AG (AG 'USED_LST ASET)
                  (AG 'ANEXT ASET))
          (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:REWRITE AG-DIFF-AS)
  (:REWRITE AG-SAME-AS)
  :UP
  (:CLAIM (INTEGERP (AG (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG 'ANEXT ASET))))
  (:CLAIM (<= 0
              (AG (AG (AG 'USED_LST ASET)
                      (AG 'ANEXT ASET))
                  (AG 'ANEXT ASET))))
  (:CLAIM (< (AG (AG (AG 'USED_LST ASET)
                     (AG 'ANEXT ASET))
                 (AG 'ANEXT ASET))
             (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :TOP :BASH))


(DEFTHMD BITS-AG-AG-USED_LST-AG-AG-USED_LST-REWRITE--THM
  (IMPLIES
   (AND (ASETP ASET)
        (NOT (EQUAL (AG 'USED_LST ASET)
                    (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET)))))
   (= (BITS (AG (AG 'USED_LST ASET)
                    (AS (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET))
                        (AS (AG 'USED_LST ASET)
                            (AG (AG (AG 'USED_LST ASET)
                                    (AG 'ANEXT ASET))
                                (AG 'ANEXT ASET))
                            (AG 'ANEXT ASET))))
            63 0)
      (AG (AG (AG 'USED_LST ASET)
                  (AG 'ANEXT ASET))
          (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:REWRITE AG-DIFF-AS)
  (:REWRITE AG-SAME-AS)
  :UP
  (:CLAIM (INTEGERP (AG (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG 'ANEXT ASET))))
  (:CLAIM (<= 0 (AG (AG (AG 'USED_LST ASET)
                        (AG 'ANEXT ASET))
                    (AG 'ANEXT ASET))))
  (:CLAIM (< (AG (AG (AG 'USED_LST ASET)
                     (AG 'ANEXT ASET))
                 (AG 'ANEXT ASET))
             (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :TOP :BASH))


(defthm aset_del_head-free_head--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset))
   (= (free_head (aset_del_head aset))
      (used_head aset))))

(defthm aset_del_head-free_lst--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (< (ag 'free_lst aset) (ARR_SZ)))
   (= (ag 'free_lst (aset_del_head aset))
      (ag 'free_lst aset)))
  :hints (("Goal" :cases ((not (= (used_head aset) (ag 'used_lst aset)))
                          (= (used_head aset) (ag 'used_lst aset))))
          ("Subgoal 2" :in-theory (e/d (aset_transfer-1-aset--thm) ()))
          ("Subgoal 1" :in-theory (e/d (aset_transfer-1-used-len-eq-1-aset--thm) ()))))


(defthm aset_del_head-used_head--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (not (= (used_head aset) (ag 'used_lst aset))))
   (= (used_head (aset_del_head aset))
      (ag (used_head aset) (ag 'anext aset)))))


(defthm aset_del_head-used_head-when-used_head-eq-used_lst--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (= (used_head  aset) (ag 'used_lst aset)))
   (= (used_head (aset_del_head aset))
      (ARR_SZ))))


(defthm aset_del_head-used_lst--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (not (= (used_head  aset) (ag 'used_lst aset))))
   (= (ag 'used_lst (aset_del_head aset))
      (ag 'used_lst aset))))

(defthm aset_del_head-used_lst-when-used_head-eq-used_lst--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (= (used_head  aset) (ag 'used_lst aset)))
   (= (ag 'used_lst (aset_del_head aset))
      (ARR_SZ))))


;;;=+=+=+=+=+=+

(DEFTHMD BITS-AG-AG-USED_LST-AG-AG-FREE_LST-REWRITE--THM
  (IMPLIES
   (AND (ASETP ASET)
        (NOT (EQUAL (AG 'USED_LST ASET)
                    (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET)))))
   (= (BITS (AG (AG 'USED_LST ASET)
                    (AS (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG (AG 'FREE_LST ASET)
                            (AG 'ANEXT ASET))
                        (AS (AG 'USED_LST ASET)
                            (AG (AG (AG 'USED_LST ASET)
                                    (AG 'ANEXT ASET))
                                (AG 'ANEXT ASET))
                            (AG 'ANEXT ASET))))
            63 0)
      (AG (AG (AG 'USED_LST ASET)
                  (AG 'ANEXT ASET))
          (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:REWRITE AG-DIFF-AS)
  (:REWRITE AG-SAME-AS)
  :UP
  (:CLAIM (INTEGERP (AG (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG 'ANEXT ASET))))
  (:CLAIM (<= 0
              (AG (AG (AG 'USED_LST ASET)
                      (AG 'ANEXT ASET))
                  (AG 'ANEXT ASET))))
  (:CLAIM (< (AG (AG (AG 'USED_LST ASET)
                     (AG 'ANEXT ASET))
                 (AG 'ANEXT ASET))
             (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :TOP :BASH))


(DEFTHMD BITS-AG-AG-USED_LST-AG-AG-USED_LST-REWRITE--THM
  (IMPLIES
   (AND (ASETP ASET)
        (NOT (EQUAL (AG 'USED_LST ASET)
                    (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET)))))
   (= (BITS (AG (AG 'USED_LST ASET)
                    (AS (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET))
                        (AS (AG 'USED_LST ASET)
                            (AG (AG (AG 'USED_LST ASET)
                                    (AG 'ANEXT ASET))
                                (AG 'ANEXT ASET))
                            (AG 'ANEXT ASET))))
            63 0)
      (AG (AG (AG 'USED_LST ASET)
                  (AG 'ANEXT ASET))
          (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:REWRITE AG-DIFF-AS)
  (:REWRITE AG-SAME-AS)
  :UP
  (:CLAIM (INTEGERP (AG (AG (AG 'USED_LST ASET)
                            (AG 'ANEXT ASET))
                        (AG 'ANEXT ASET))))
  (:CLAIM (<= 0 (AG (AG (AG 'USED_LST ASET)
                        (AG 'ANEXT ASET))
                    (AG 'ANEXT ASET))))
  (:CLAIM (< (AG (AG (AG 'USED_LST ASET)
                     (AG 'ANEXT ASET))
                 (AG 'ANEXT ASET))
             (EXPT 2 64)))
  (:REWRITE BITS-ELIM--THM)
  :TOP :BASH))


(defthm aset_del_head-avals-unaffected--thm
  (= (ag 'avals (aset_del_head aset)) (ag 'avals aset)))

(defthm aset_del-avals-unaffected--thm
  (= (ag 'avals (aset_del val aset)) (ag 'avals aset)))


(include-book "aset_find_val_from-thms")


(defthm aset_del-eq-aset_del_head-as-used_lst--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (no-dups-anext aset)
        (unsigned-byte-p 64 val)
        (< (aset_find_val_from (ag 'used_lst aset) val aset) (ARR_SZ)))
   (= (aset_del val aset)
      (aset_del_head (as 'used_lst
                         (aset_find_val_from (ag 'used_lst aset) val aset)
                         aset))))
  :hints (("Subgoal 2" :use (:instance aset_find_val_from-ne-free_lst--thm))
          ("Subgoal 1" :use (:instance aset_find_val_from-ne-free_lst--thm))))


(DEFTHM ASET_DEL-EQ-ASET_DEL_HEAD-WHEN-USED_HEAD-AVALS-EQ-VAL--THM
  (IMPLIES
   (AND (ASETP ASET)
        (ASET-USED-TO-FREE-PRECONDITIONP ASET)
        ;; Not strictly necessary
	(NO-DUPS-ANEXT ASET)
        (UNSIGNED-BYTE-P 64 VAL)
        (EQUAL (SI (AG (USED_HEAD ASET) (AG 'AVALS ASET)) 64)
               (SI VAL 64))
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ)))
   (= (ASET_DEL VAL ASET)
      (ASET_DEL_HEAD ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (= (ASET_DEL VAL ASET)
             (ASET_DEL_HEAD (AS 'USED_LST
                                (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET_DEL-EQ-ASET_DEL_HEAD-AS-USED_LST--THM))))
  (:CASESPLIT (= (USED_HEAD ASET) (AG 'USED_LST ASET)))
  (:DIVE 1)
  (:= (ASET_DEL_HEAD (AS 'USED_LST
                         (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                         ASET)))
  (:DIVE 1 2)
  (:REWRITE ASET_FIND_VAL_FROM-LT-ARR_SZ-USED_HEAD-EQ-USED_LST--THM)
  :UP :S :UP :TOP :BASH (:CONTRAPOSE 13)
  (:DIVE 1 1 1 1)
  (:= (AG (AG 'USED_LST ASET)
          (AG 'ANEXT ASET)))
  :TOP (:CONTRAPOSE 13)
  (:DIVE 1)
  (:= (ASET_DEL_HEAD (AS 'USED_LST
                         (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                         ASET)))
  (:DIVE 1 2)
  (:REWRITE ASET_FIND_VAL_FROM)
  :S :S
  (:CLAIM (NOT (EQUAL (AG 'USED_LST ASET)
                      (AG (AG 'USED_LST ASET)
                          (AG 'ANEXT ASET)))))
  (:S :HANDS-OFF (ARR_SZ))
  (:DIVE 2)
  (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S :S (:CLAIM (< 0 (AG 'USED_LST ASET)))
  :S
  (:CLAIM (NOT (EQUAL (AG (AG (AG 'USED_LST ASET)
                              (AG 'ANEXT ASET))
                          (AG 'ANEXT ASET))
                      (AG (AG 'USED_LST ASET)
                          (AG 'ANEXT ASET)))))
  :S (:DIVE 1)
  (:= (1- (ARR_SZ)))
  :UP (:REWRITE ASET_FIND_VAL_FROM-LOOP-0)
  :S (:DIVE 1 2)
  (:= (+ (ARR_SZ) 3))
  :UP :UP
  (:CLAIM (NOT (EQUAL (AG 'USED_LST ASET) (+ (ARR_SZ) 3))))
  :S :UP :S :UP :S :TOP :BASH))


(defthm aset_del-free_lst--thm
  (implies
   (and (asetp aset)
        (aset-used-to-free-preconditionp aset)
        (< (ag 'free_lst aset) (ARR_SZ))
        (< (aset_find_val_from (used_head aset) val aset) (arr_sz)))
   (= (ag 'free_lst (aset_del val aset))
      (ag 'free_lst aset)))
  :hints (("Goal" :in-theory (e/d (aset_transfer) ()))))


(defthmd not-member-append-2--thm
  (implies (not (member-equal x (append a b)))
           (not (member-equal x b))))


(DEFTHMD ASET_DEL-ROTATE-ASETP--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ)))
   (ASETP (AS 'USED_LST
              (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
              ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (INTEGERP (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))
    :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-INTEGERP--THM (PREVI (USED_HEAD ASET))))))
  (:CLAIM (ASETP (AS 'USED_LST
                     (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     ASET)))
  (:CLAIM (< 0 (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                   (AG 'ANEXT ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET-AG-INDEX-OF-ANEXT-GT-0--THM
                                    (IDX (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))))))
  (:CLAIM (< (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                 (AG 'ANEXT ASET))
             (ARR_SZ))
   :HINTS (("Goal" :USE (:INSTANCE ASET-AG-INDEX-OF-ANEXT-LT-ARR_SZ--THM
                                    (IDX (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))))))
  (:CLAIM (ASETP (AS 'USED_LST
                     (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     ASET)))
  :BASH))


(DEFTHMD ASET_DEL-PRECONDITIONP--THM
  (IMPLIES
   (AND (ASETP ASET)
        (ASET-USED-TO-FREE-PRECONDITIONP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ))
	(NO-DUPS-ANEXT ASET))
   (ASET-USED-TO-FREE-PRECONDITIONP (AS 'USED_LST
                                        (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                        ASET)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CASESPLIT (= (USED_HEAD ASET) (AG 'USED_LST ASET)))
  (:CLAIM (= (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
             (AG 'USED_LST ASET))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LT-ARR_SZ-USED_HEAD-EQ-USED_LST--THM))))
   :BASH
  (:CLAIM (NOT (EQUAL (AG (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                              (AG 'ANEXT ASET))
                          (AG 'ANEXT ASET))
                      (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                          (AG 'ANEXT ASET))))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LT-ARR_SZ-AG-ANEXT-NO-CYCLE--THM))))
  (:CLAIM (NOT (EQUAL (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                      (FREE_HEAD ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-NE-FREE_HEAD--THM))))
  (:CLAIM (NOT (EQUAL (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                      (AG 'FREE_LST ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-NE-FREE_LST--THM))))
  (:CLAIM (NOT (EQUAL (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                          (AG 'ANEXT ASET))
                      (FREE_HEAD ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LT-ARR_SZ-AG-ANEXT-NE-FREE_HEAD--THM))))
  (:CLAIM (NOT (EQUAL (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                          (AG 'ANEXT ASET))
                      (AG 'FREE_LST ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-LT-ARR_SZ-AG-ANEXT-NE-FREE_LST--THM))))
  (:DIVE 1 1)
  (:REWRITE AG-DIFF-AS)
  :TOP
  (:DIVE 2 1 1)
  (:CLAIM (ASETP (AS 'USED_LST
                     (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     ASET)))
  (:CLAIM (< (AG 'USED_LST
                 (AS 'USED_LST
                     (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     ASET))
             (ARR_SZ)))
  (:REWRITE USED_HEAD-OPENER--THM)
  (:DIVE 1)
  :S :UP :UP (:DIVE 1 2)
  (:REWRITE AG-DIFF-AS)
  :UP :UP
  (:CLAIM (< (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                 (AG 'ANEXT ASET))
             (ARR_SZ)))
  :UP (:DIVE 2 1 1)
  :S :TOP :S :S (:DIVE 1 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :S :UP :UP :S
  (:CLAIM (NOT (EQUAL (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                          (AG 'ANEXT ASET))
               (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET))))
  (:CASESPLIT (EQUAL (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                              (AG 'ANEXT ASET))
                          (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)))
  :S :S (:DIVE 1 1 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :S :UP :UP (:DIVE 2)
  (:REWRITE USED_HEAD-OPENER--THM)
  :S :UP :UP :S (:DIVE 1 2)
  (:REWRITE USED_HEAD-OPENER--THM)
  :S :UP :UP :S
  (:DIVE 1 2)
  (:= (ARR_SZ)) :UP :UP
  (:DIVE 2 2)
  (:= (ARR_SZ)) :UP :UP
  (:DIVE 1 1)
  (:CASESPLIT (= (AG 'FREE_LST ASET) (ARR_SZ)))
  (:CLAIM (= (FREE_HEAD ASET) (ARR_SZ))
    :HINTS (("Goal" :USE (:INSTANCE FREE_HEAD-EQ-ARR_SZ-IFF--THM))))
  :UP :UP :S :UP :UP
  (:CLAIM (NOT (EQUAL (FREE_HEAD ASET) (ARR_SZ)))
    :HINTS (("Goal" :USE (:INSTANCE FREE_HEAD-EQ-ARR_SZ-IFF--THM))))
  :S
  (:DIVE 1 2)
  (:= (ARR_SZ)) :UP :UP
  (:CLAIM (< (FREE_HEAD ASET) (ARR_SZ)))
  :S
  (:CLAIM (ACL2-NUMBERP (AG 'FREE_LST ASET)))
  :S (:DIVE 1 2)
  (:= (ARR_SZ)) :UP :UP
  (:CLAIM (< (AG 'FREE_LST ASET) (ARR_SZ)))
  :BASH))


(DEFTHM ASET_DEL-FREE_HEAD--THM
  (IMPLIES
   (AND (ASETP ASET)
        (ASET-USED-TO-FREE-PRECONDITIONP ASET)
        (UNSIGNED-BYTE-P 64 VAL)
	(NO-DUPS-ANEXT ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ)))
   (= (FREE_HEAD (ASET_DEL VAL ASET))
      (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
          (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:CLAIM (= (ASET_DEL VAL ASET)
             (ASET_DEL_HEAD (AS 'USED_LST
                                (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET_DEL-EQ-ASET_DEL_HEAD-AS-USED_LST--THM))))
  (:= (ASET_DEL_HEAD (AS 'USED_LST
                         (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                         ASET)))
  (:CLAIM (ASETP (AS 'USED_LST
                     (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     ASET))
    :HINTS (("Goal" :USE (:INSTANCE ASET_DEL-ROTATE-ASETP--THM))))
  (:CLAIM (ASET-USED-TO-FREE-PRECONDITIONP (AS 'USED_LST
                                               (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                               ASET))
    :HINTS (("Goal" :USE (:INSTANCE ASET_DEL-PRECONDITIONP--THM))))
  (:CLAIM (= (FREE_HEAD (ASET_DEL_HEAD (AS 'USED_LST
                                           (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                           ASET)))
             (USED_HEAD (AS 'USED_LST
                            (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                            ASET)))
   :HINTS (("Goal" :USE
            (:INSTANCE ASET_DEL_HEAD-FREE_HEAD--THM
                        (ASET (AS 'USED_LST
                                  (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                  ASET))))))
  :UP
  (:= (USED_HEAD (AS 'USED_LST
                     (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     ASET)))
  (:= (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
          (AG 'ANEXT ASET)))
  :UP :BASH))


(DEFTHM ASET_DEL-VAL-AT-FREE_HEAD--THM
  (IMPLIES
   (AND (ASETP ASET)
        (ASET-USED-TO-FREE-PRECONDITIONP ASET)
	(NO-DUPS-ANEXT ASET)
        (UNSIGNED-BYTE-P 64 VAL)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ)))
   (= (SI (AG (FREE_HEAD (ASET_DEL VAL ASET)) (AG 'AVALS (ASET_DEL VAL ASET))) 64)
      (SI VAL 64)))
 :INSTRUCTIONS
 (:PROMOTE
  (:CLAIM (= (FREE_HEAD (ASET_DEL VAL ASET))
             (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                 (AG 'ANEXT ASET)))
          :HINTS (("Goal" :USE (:INSTANCE ASET_DEL-FREE_HEAD--THM))))
  (:CLAIM
   (= (SI (AG (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                  (AG 'ANEXT ASET))
              (AG 'AVALS ASET))
          64)
      (SI VAL 64))
   :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-AG-ANEXT-OF-AG-AVALS--THM))))
  (:CLAIM
   (= (AG 'AVALS (ASET_DEL VAL ASET)) (AG 'AVALS ASET))
   :HINTS (("Goal" :USE (:INSTANCE ASET_DEL-AVALS-UNAFFECTED--THM))))
  (:DIVE 1 1 2)
  (:= (AG 'AVALS ASET))
  :UP (:DIVE 1)
  (:= (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
          (AG 'ANEXT ASET)))
  :TOP :BASH))


(DEFTHMD ASET_DEL-ROTATE-USED_HEAD-NE-USED_LST--THM
  (IMPLIES
   (AND (ASETP ASET)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ))
        (NOT (= (AG 'USED_LST ASET) (USED_HEAD ASET))))
   (NOT (= (USED_HEAD (AS 'USED_LST
                          (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                          ASET))
           (AG 'USED_LST (AS 'USED_LST
                              (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                              ASET)))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:CLAIM (ASETP (AS 'USED_LST
                     (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     ASET)))
  (:CLAIM (< (AG 'USED_LST
                 (AS 'USED_LST
                     (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     ASET))
             (ARR_SZ)))
  (:REWRITE USED_HEAD-OPENER--THM)
  (:DIVE 1)
  :S :UP (:DIVE 2)
  :S :UP :UP (:DIVE 2)
  :S :TOP
  (:CLAIM (NOT (= (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                      (AG 'ANEXT ASET))
                  (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)))
    :HINTS (("Goal" :USE (:INSTANCE ASET_FIND_VAL_FROM-AG-VALS-NO-CYCLE--THM))))
  :BASH))
 

(DEFTHM ASET_DEL-USED_HEAD--THM
  (IMPLIES
   (AND (ASETP ASET)
        (ASET-USED-TO-FREE-PRECONDITIONP ASET)
	(NO-DUPS-ANEXT ASET)
        (UNSIGNED-BYTE-P 64 VAL)
        (< (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET) (ARR_SZ))
        (NOT (= (USED_HEAD ASET) (AG 'USED_LST ASET))))
   (= (USED_HEAD (ASET_DEL VAL ASET))
      (AG (AG (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
              (AG 'ANEXT ASET))
          (AG 'ANEXT ASET))))
 :INSTRUCTIONS
 (:PROMOTE
  (:DIVE 1 1)
  (:CLAIM (= (ASET_DEL VAL ASET)
             (ASET_DEL_HEAD (AS 'USED_LST
                                (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                ASET)))
   :HINTS (("Goal" :USE (:INSTANCE ASET_DEL-EQ-ASET_DEL_HEAD-AS-USED_LST--THM))))
  (:= (ASET_DEL_HEAD (AS 'USED_LST
                         (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                         ASET)))
  (:CLAIM (ASETP (AS 'USED_LST
                     (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                     ASET))
          :HINTS (("Goal" :USE (:INSTANCE ASET_DEL-ROTATE-ASETP--THM))))
  (:CLAIM (ASET-USED-TO-FREE-PRECONDITIONP (AS 'USED_LST
                                               (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                               ASET))
    :HINTS (("Goal" :USE (:INSTANCE ASET_DEL-PRECONDITIONP--THM))))
  (:CLAIM (NOT (= (USED_HEAD (AS 'USED_LST
                                 (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                 ASET))
                  (AG 'USED_LST (AS 'USED_LST
                                     (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                     ASET))))
    :HINTS (("Goal" :USE (:INSTANCE ASET_DEL-ROTATE-USED_HEAD-NE-USED_LST--THM))))
  (:CLAIM
   (= (USED_HEAD (ASET_DEL_HEAD (AS 'USED_LST
                                    (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                    ASET)))
      (AG (USED_HEAD (AS 'USED_LST
                         (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                         ASET))
          (AG 'ANEXT (AS 'USED_LST
                         (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                         ASET))))
   :HINTS (("Goal" :USE
            (:INSTANCE ASET_DEL_HEAD-USED_HEAD--THM
                        (ASET (AS 'USED_LST
                                  (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                                  ASET))))))
  :UP
  (:= (AG (USED_HEAD (AS 'USED_LST
                         (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                         ASET))
          (AG 'ANEXT
              (AS 'USED_LST
                  (ASET_FIND_VAL_FROM (AG 'USED_LST ASET) VAL ASET)
                  ASET))))
  (:DIVE 1)
  (:REWRITE USED_HEAD-OPENER--THM)
  :S :UP :S :TOP :BASH))
